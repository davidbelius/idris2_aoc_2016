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

parseChecksum : String -> Result Checksum
parseChecksum s = let (n ** v) = unpackToVect s
                   in case decEq n 7 of
                        Yes Refl => Ok $ init $ tail v
                        No  _    => Err "The checksum '\{s}' is not of the right length"

parseLine : String -> Result (String, Int, Checksum)
parseLine line = let (name,rest)    = breakOnLast (=='-') line
                     (numStr,rest2) = break (=='[') rest                     
                  in case (parseNonNegative numStr, parseChecksum rest2) of
                          (Nothing                , _                  )  => Err "Could not parse room id '\{numStr}'"
                          (_                      , Err msg            )  => Err $ "Could not parse checksum: \{msg}"
                          (Just num               , Ok checksum        )  => Ok  (name, num, checksum)

parseInput : String -> Result (List (String, Int, Checksum))
parseInput cts = let results = map parseLine $ lines cts
                     errs    = mapMaybe getErrMsg results
                     nonErrs = mapMaybe getOk results
                  in case errs==[] of
                        True  => Ok nonErrs
                        False => Err $ "At least one parse error: " ++ (concat $ intersperse ". " errs)                         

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
                        Err err => do putStrLn "Couldn't parse input: \{err}"
                        Ok l    => do let validData = filter checkChecksum l
                                      putStrLn $ show $ sum $ map (fst . snd) $ validData
                                      let decrypted = map (\(name,id,_) => (shiftCipher id name,id)) validData
                                      let cands = filter ((isInfixOf "object") . fst) decrypted
                                      putStrLn $ show cands
        Left  err => putStrLn $ show err