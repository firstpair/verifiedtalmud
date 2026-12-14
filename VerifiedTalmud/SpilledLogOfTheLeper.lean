import VerifiedTalmud.Catalog
/-! 61a:13–14. The pair gives the stage (1 Sanctuary, 2 thumbs) and the number of sprinklings already counted. The first tanna has him bring another log and begin the stage again; Rabbi Elazar and Rabbi Shimon say he continues from where he stopped. The second flag selects their view; three sprinklings done is illustrative. Rabbi Shimon in this baraita is taken as Rabbi Shimon bar Yoḥai; plain Rabbi Elazar is left unnamed. He brings another log and begins with the thumbs; the first tanna restarts that stage, while Rabbi Elazar and Rabbi Shimon continue from where he stopped. One placement done is illustrative. -/
namespace Talmud.SpilledLogOfTheLeper
open Catalog

def paragraph13 : List String := ["ולא", "והתניא", "נתן", "מקצת", "מתנות", "שבפנים", "ונשפך", "הלוג", "יביא", "לוג", "אחר", "ויתחיל", "בתחילה", "במתנות", "שבהיכל", "רבי", "אלעזר", "ור\"ש", "אומרים", "ממקום", "שפסק", "הוא", "מתחיל"]
def paragraph14 : List String := ["גמר", "מתנות", "שבהיכל", "ונשפך", "הלוג", "יביא", "לוג", "אחר", "ויתחיל", "בתחילה", "במתנות", "שבבהונות", "נתן", "מקצת", "מתנות", "בבהונות", "ונשפך", "הלוג", "יביא", "לוג", "[אחר]", "ויתחיל", "בתחילה", "במתנות", "שבבהונות", "רבי", "אלעזר", "ורבי", "שמעון", "אומרים", "ממקום", "שפסק", "הוא", "מתחיל", "גמר", "מתנות", "שבבהונות", "ונשפך", "הלוג", "דברי", "הכל", "מתנות", "הראש", "לא", "מעכבות"]

def words : List String := paragraph13 ++ paragraph14
abbrev restartPoint (stage done : Nat) (resume : Bool) : Nat × Nat := if resume then (stage, done) else (stage, 0)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 50).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["ממקום", "שפסק", "הוא", "מתחיל"]) ∧
    (restartPoint 1 3 false = (1, 0) ∧ restartPoint 1 3 true = (1, 3)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 5 = ["גמר", "מתנות", "שבהיכל", "ונשפך", "הלוג"]) ∧
    (restartPoint 2 1 false = (2, 0) ∧ restartPoint 2 1 true = (2, 1)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpilledLogOfTheLeper
