import VerifiedTalmud.Catalog
/-! 38a:14–15. He is liable for each kind separately. Rav Aḥa son of Rav Ika explains the word “even”: wheat is included in “wheats”, and so for barley and spelt. -/
namespace Talmud.EvenOneGrainOfEach
open Catalog

def paragraph14 : List String := ["תא", "שמע", "מדידיה", "ר'", "מאיר", "אומר", "אפילו", "חטה", "ושעורה", "וכוסמת", "חייב", "על", "כל", "אחת", "ואחת", "תני", "חטה", "שעורה", "כוסמת"]
def paragraph15 : List String := ["מאי", "אפילו", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "אפילו", "חטה", "בכלל", "חטין", "ושעורה", "בכלל", "שעורין", "וכוסמת", "בכלל", "כוסמין:"]

def words : List String := paragraph14 ++ paragraph15
abbrev offerings (kinds : Nat) (eachSeparately : Bool) : Nat := if eachSeparately then kinds else 1
abbrev covered (claimPlural oathSingular singularWithinPlural : Bool) := !(claimPlural && oathSingular) || singularWithinPlural

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["מאיר", "אומר", "אפילו"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 22).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 6).take 9 = ["אפילו", "חטה", "ושעורה", "וכוסמת", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (offerings 3 true = 3 ∧ offerings 3 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 27).take 4 = ["אפילו", "חטה", "בכלל", "חטין"]) ∧
    (covered true true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EvenOneGrainOfEach
