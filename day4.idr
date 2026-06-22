import System.File
import Data.String
import Data.List1
import Data.Vect
import Data.Nat
import Decidable.Equality
import Data.SortedMap

import MyLib

Checksum : Type
Checksum = Vect 5 Char

parseChecksum : String -> Maybe Checksum
parseChecksum s = let (n ** v) = unpackToVect s
                   in case decEq n 7 of
                        Yes Refl => Just $ init $ tail v
                        No  _    => Nothing

parseLine : String -> Maybe (String, Int, Checksum)
parseLine line = let (name,rest)    = breakOnLast (=='-') line
                     (numStr,rest2) = break (=='[') rest                     
                  in case (parseNonNegative numStr, parseChecksum rest2) of
                          (Nothing                , _                  )  => Nothing
                          (_                      , Nothing            )  => Nothing
                          (Just num               , Just checksum      )  => Just ( name, num, checksum)

parseInput : String -> Maybe (List (String, Int, Checksum))
parseInput cts = let res = map parseLine $ lines cts
                  in case Nothing `elem` res of
                          True  => Nothing
                          False => Just $ mapMaybe id res

elemCounts : (Eq t, Ord t) => List t -> SortedMap t Int
elemCounts l = foldl (\acc,elem => insertWith (+) elem 1 acc) empty l

charCounts : String -> SortedMap Char Int
charCounts = elemCounts . unpack

computeChecksum : String -> Maybe Checksum
computeChecksum name = let counts  = the (List (Char,Int)) $ toList $ charCounts $ trim '-' name
                           counts' = map (\(x,y) => (-y,x)) counts
                           sortedCounts = sort counts'
                           topChars = map snd (take 5 sortedCounts)
                        in listToVectMaybe 5 topChars

checkChecksum : (String,Int,Checksum) -> Bool
checkChecksum (name,_,checksum) = case computeChecksum name of
                                    Nothing  => False
                                    Just chk => chk==checksum

{--
nth : (n : Nat) -> {k : Nat } -> NTuple k t -> {auto 0 prf : LT n k} -> t
nth {k=2} 0 (x, _) = x
nth {k=2} 1 (_, y) = y
nth {k = S (S (S _))} 0 (x,_) = x
nth {k = S (S (S _))} (S n) (_,y) = nth n y {prf = fromLteSucc prf}


a : Int
a = nth 2 {k=3} (the (Int,Int,Int) (1,2,3))

--}


shiftLetter : Int -> Char -> Char
shiftLetter n c = let k = (ord c) - (ord 'a')
                   in if 0<=k && k <= 25
                         then chr $ (mod (k+n) 26) + (ord 'a')
                         else c

shiftCipher : Int -> String -> String
shiftCipher n = pack . (map $ shiftLetter n) . unpack


main : IO ()
main = do
    res <- readFile "day4_input.txt"
    case res of
        Right cts => case parseInput cts of
                        Nothing => do putStrLn "Couldn't parse input"
                        Just l  => do let validData = filter checkChecksum l
                                      putStrLn $ show $ sum $ map (fst . snd) $ validData
                                      let decrypted = map (\(name,id,_) => (shiftCipher id name,id)) validData
                                      let cands = filter ((isInfixOf "object") . fst) decrypted
                                      putStrLn $ show cands
        Left  err => putStrLn $ show err