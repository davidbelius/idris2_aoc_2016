import System.File
import Data.String
import Data.Vect
import Decidable.Equality

import MyLib


parseLine : String -> List Int
parseLine = (map parsePositiveCrash) . words

parseInput : String -> List (List Int)
parseInput = (map parseLine) . lines

isValidTriangle : (Int, Int, Int) -> Bool
isValidTriangle (l1,l2,l3) = case (l1<=l2, l1<=l3, l2<=l3) of
                                  (False , _     , _     ) => isValidTriangle (l2,l1,l3)
                                  (_     , False , _     ) => isValidTriangle (l3,l2,l1)
                                  (_     , _     , False ) => isValidTriangle (l1,l3,l2)
                                  _                        => l3 < (l1 + l2)

main : IO ()
main = do
    res <- readFile "day3_input.txt"    
    case res of
        Right cts => do
                      let parsedInput = parseInput cts
                      let parsedInputTripples = map (listToNTupleMaybe 3) $ parsedInput
                      case (Nothing `elem` parsedInputTripples) of
                        True  => putStrLn "Parse error"
                        False => do 
                                  let parsedInputTripplesJust = catMaybes parsedInputTripples
                                  putStrLn $ show $ count id $ map isValidTriangle parsedInputTripplesJust                      
                                  putStrLn $ show $ count id $ map isValidTriangle $ chunksOf 3 $ concat $ transpose parsedInput
        Left err  => putStrLn $ show $ err