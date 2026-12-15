import VerifiedTalmud.Catalog
/-! 16a:1–3. Use parallel disqualification of the offered animal and officiant as one possible objection to the analogy. Model the separate objection that the impure priest conveys impurity. The model addresses these objections alone. -/
namespace Talmud.DifferentObjectionsToThePriestlyAnalogies
open Catalog

def paragraph1 : List String := ["זר", "שאינו", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]
def paragraph2 : List String := ["מה", "לבעל", "מום", "שכן", "עשה", "בו", "קרב", "כמקריב"]
def paragraph3 : List String := ["טמא", "יוכיח", "מה", "לטמא", "שכן", "מטמא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev objection (parallel transmits : Bool) := parallel || transmits

theorem textualCase  :
    ((words.drop 0).take 8 = ["זר", "שאינו", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"] ∧
     (words.drop 8).take 8 = ["מה", "לבעל", "מום", "שכן", "עשה", "בו", "קרב", "כמקריב"]) ∧
    (objection true false = true ∧ objection false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 16).take 6 = ["טמא", "יוכיח", "מה", "לטמא", "שכן", "מטמא"]) ∧
    (objection false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DifferentObjectionsToThePriestlyAnalogies
