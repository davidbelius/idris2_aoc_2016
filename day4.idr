import System.File
import Data.String
import Data.List1
import Data.Vect
import Data.Nat
import Decidable.Equality

-- Not used
wordsBy : Char -> String -> List1 String
wordsBy delim = split (==delim)

both : (a->b) -> (a,a) -> (b,b)
both f = bimap f f

breakOnLast : (Char -> Bool) -> String -> (String,String)
breakOnLast f = swap . (both reverse) . (break f) . reverse

unpackToVect : String -> (n ** Vect n Char)
unpackToVect s = let l = unpack s
                  in (length l ** fromList l)

Checksum : Type
Checksum = Vect 5 Char

parseChecksum : String -> Maybe Checksum
parseChecksum s = let (n ** v) = unpackToVect s
                   in case decEq n 7 of
                        Yes Refl => Just $ init $ tail v
                        No  _    => Nothing

parseNonNegative : String -> Maybe Int
parseNonNegative = parsePositive

trim : Char -> String -> String
trim c = pack . filter (/=c) . unpack

parseLine : String -> Maybe (String, Int, Checksum)
parseLine line = let (name,rest)    = breakOnLast (=='-') line
                     (numStr,rest2) = break (=='[') rest                     
                  in case (parseNonNegative numStr, parseChecksum rest2) of
                          (Nothing                , _                  )  => Nothing
                          (_                      , Nothing            )  => Nothing
                          (Just num               , Just checksum       ) => Just ( trim '-' name, num, checksum)

parseInput : String -> Maybe (List (String, Int, Checksum))
parseInput cts = let res = map parseLine $ lines cts
                  in case Nothing `elem` res of
                          True  => Nothing
                          False => Just $ mapMaybe id res

main : IO ()
main = do
    res <- readFile "day4_input.txt"
    case res of
        Right cts => case parseInput cts of
                        Nothing => do putStrLn "Couldn't parse input"
                        Just l  => do putStrLn $ show l
        Left  err => putStrLn $ show err