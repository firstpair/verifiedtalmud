import VerifiedTalmud.Catalog
/-! 73a:5–6. In one hundred and one: one part in a hundred of permitted produce. The first flag marks teruma or first fruits, the second an uncircumcised man. He may not eat teruma or first fruits; the argument is that the mishna would list this as a contrast with tithe. -/
namespace Talmud.TerumaAndFirstFruitsInOneHundredOne
open Catalog

def paragraph5 : List String := ["והן", "נכסי", "כהן", "ועולין", "באחד", "ומאה", "וטעונין", "רחיצת", "ידים", "והערב", "שמש", "הרי", "אלו", "בתרומה", "ובבכורים", "מה", "שאין", "כן", "במעשר"]
def paragraph6 : List String := ["ואם", "איתא", "ניתני", "ערל", "אסור", "בהן", "מה", "שאין", "כן", "במעשר"]

def words : List String := paragraph5 ++ paragraph6
abbrev nullifiedIn (total : Nat) : Bool := total ≥ 101
abbrev uncircumcisedMayEat (terumaOrFirstFruits uncircumcised : Bool) : Bool := !(terumaOrFirstFruits && uncircumcised)

theorem textualCase  :
    ((words.drop 3).take 3 = ["ועולין", "באחד", "ומאה"]) ∧
    (nullifiedIn 101 = true ∧ nullifiedIn 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 21).take 8 = ["ניתני", "ערל", "אסור", "בהן", "מה", "שאין", "כן", "במעשר"]) ∧
    (uncircumcisedMayEat true u = !u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TerumaAndFirstFruitsInOneHundredOne
