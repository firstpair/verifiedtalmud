import VerifiedTalmud.Catalog
/-! 52a:25. Remove the prefixed preposition from the second form to compare Job and enemy. The first and final letters agree. Reversing the middle pair exchanges yod and vav. The resulting four-letter word differs from the starting name. -/
namespace Talmud.JobAndEnemyInTheStorm
open Catalog

def words : List String := ["ומי", "איכא", "כה\"ג", "והכתיב", "(איוב", "ט,", "יז)", "אשר", "בשערה", "ישופני", "והרבה", "פצעי", "חנם", "ואמר", "רבא", "איוב", "בסערה", "חירף", "בסערה", "השיבוהו", "בסערה", "חירף", "אמר", "לפניו", "רבש\"ע", "שמא", "רוח", "סערה", "עברה", "לפניך", "ונתחלפה", "לך", "בין", "איוב", "לאויב", "בסערה", "השיבוהו", "(איוב", "לח", ")", "ויען", "ה'", "את"]

abbrev jobLetters := "איוב".toList
abbrev enemyLetters := "אויב".toList

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["ואמר", "רבא"]) else
  if p = «job-of-uz» then decide ((words.drop 15).take 1 = ["איוב"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 30).take 5 = ["ונתחלפה", "לך", "בין", "איוב", "לאויב"]) ∧
    (jobLetters.head? = enemyLetters.head? ∧ jobLetters.getLast? = enemyLetters.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 15).take 3 = ["איוב", "בסערה", "חירף"] ∧
     (words.drop 32).take 3 = ["בין", "איוב", "לאויב"]) ∧
    (jobLetters.take 1 ++ ((jobLetters.drop 1).take 2).reverse ++ jobLetters.drop 3 = enemyLetters ∧ jobLetters ≠ enemyLetters) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JobAndEnemyInTheStorm
