import VerifiedTalmud.Catalog
/-! 120a:9–10. Foods are 0 the Paschal lamb, 1 matza, 2 bitter herbs. The uncircumcised may not eat the offering but eats matza and bitter herbs, and the impure is no worse than he. The flags mark the impure case and the uncircumcised case. For the other Sage the rule is written for each, and both verses are needed. -/
namespace Talmud.MatzaForTheExcludedEater
open Catalog

def paragraph9 : List String := ["ורבא", "אמר", "לך", "טמא", "ושהיה", "בדרך", "רחוקה", "לא", "צריך", "קרא", "דלא", "גרעי", "מערל", "ובן", "נכר", "דתניא", "(שמות", "יב,", "מח)", "כל", "ערל", "לא", "יאכל", "בו", "בו", "אינו", "אוכל", "אבל", "אוכל", "במצה", "ומרור"]
def paragraph10 : List String := ["ואידך", "כתיב", "בהאי", "וכתיב", "בהאי", "וצריכי"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayEat (uncircumcised : Bool) (food : Nat) : Bool := !uncircumcised || food != 0
abbrev versesNeeded (impureCase uncircCase : Bool) : Nat := (if impureCase then 1 else 0) + (if uncircCase then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["דלא", "גרעי", "מערל", "ובן", "נכר"]) ∧
    (mayEat true 0 = false ∧ mayEat true 1 = true ∧ mayEat true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 32).take 5 = ["כתיב", "בהאי", "וכתיב", "בהאי", "וצריכי"]) ∧
    (versesNeeded true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatzaForTheExcludedEater
