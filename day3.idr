import System.File
import Data.String
import Data.Vect

import MyLib


isValidTriangle : (Int, Int, Int) -> Bool
isValidTriangle (l1,l2,l3) = case (l1<=l2, l1<=l3, l2<=l3) of
                                  (False , _     , _     ) => isValidTriangle (l2,l1,l3)
                                  (_     , False , _     ) => isValidTriangle (l3,l2,l1)
                                  (_     , _     , False ) => isValidTriangle (l1,l3,l2)
                                  _                        => l3<(l1 + l2)



listToTriple : List Int -> (Int,Int,Int)
listToTriple [a,b,c] = (a,b,c)
listToTriple _ = assert_total $ idris_crash "list must have three elements"


main : IO ()
main = do
    res <- readFile "day3_input.txt"
    case res of
        Right cts => putStrLn $ show $ count id $ map isValidTriangle $ map listToTriple $ map ( (map parsePositiveCrash) . words) $ lines cts
        Left err  => putStrLn $ show $ err