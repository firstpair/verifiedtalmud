import VerifiedTalmud.Catalog
/-! 18b:5. Record only offerings counted separately under Rava’s two clauses, first sin offerings and then provisional guilt offerings. Exclude later developments. Compare the two clauses for the same number of incidents, without treating the offerings as interchangeable. -/
namespace Talmud.RavaAwarenessCounts
open Catalog

def words : List String := ["רבא", "אמר", "אין", "ידיעות", "ספק", "מחלקות", "לחטאות", "אלא", "הכי", "קתני", "כשם", "שאם", "היתה", "לו", "ידיעה", "ודאי", "מביא", "חטאת", "על", "כל", "אחת", "ואחת", "כך", "אם", "היתה", "לו", "ידיעת", "ספק", "מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת"]

abbrev offerings (certain : Bool) (n : Nat) := if certain then (n,0) else (0,n)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["ידיעה", "ודאי", "מביא", "חטאת", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 26).take 9 = ["ידיעת", "ספק", "מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת"]) ∧
    (offerings true n = offerings false n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]
  omega

theorem consequence (c : Bool) (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["אין", "ידיעות", "ספק", "מחלקות", "לחטאות"]) ∧
    ((offerings c n).1 + (offerings c n).2 = n) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [offerings]

end Talmud.RavaAwarenessCounts
