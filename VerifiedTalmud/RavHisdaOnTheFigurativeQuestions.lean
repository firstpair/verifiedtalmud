import VerifiedTalmud.Catalog
/-! 63a:1. Width distinguishes the descriptions of the divan and quality distinguishes those of the companion. The surface nouns differ but both are read as euphemisms concerning sexual behavior. -/
namespace Talmud.RavHisdaOnTheFigurativeQuestions
open Catalog

def words : List String := ["ביין", "חרדלי", "במסב", "רחב", "או", "במסב", "קצר", "בחבר", "טוב", "או", "בחבר", "רע", "א\"ר", "חסדא", "וכולן", "לזנות"]

abbrev phrases473 := [("wide","narrow"),("good","bad")]
abbrev reading473 (divan : Bool) := (if divan then "divan" else "friend","sexual allusion")

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["א\"ר", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 5 = ["במסב", "רחב", "או", "במסב", "קצר"] ∧
     (words.drop 7).take 5 = ["בחבר", "טוב", "או", "בחבר", "רע"]) ∧
    (phrases473.map Prod.fst = ["wide","good"] ∧ phrases473.map Prod.snd = ["narrow","bad"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 4 = ["א\"ר", "חסדא", "וכולן", "לזנות"]) ∧
    ((reading473 d).2 = (reading473 (!d)).2 ∧ (reading473 d).1 ≠ (reading473 (!d)).1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavHisdaOnTheFigurativeQuestions
