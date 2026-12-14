import VerifiedTalmud.Catalog
/-! 63a:4. Read the objects of the repeated verb of seeing, preserving their order. The observation about the bird evokes judgments and the one about the ant righteousness. Verify the order of the two phrases in this report. -/
namespace Talmud.YohananTwoSightings
open Catalog

def words : List String := ["ר'", "יוחנן", "כי", "הוה", "חזי", "שלך", "אמר", "(תהלים", "לו,", "ז)", "משפטיך", "תהום", "רבה", "כי", "הוה", "חזי", "נמלה", "אמר", "(תהלים", "לו,", "ז)", "צדקתך", "כהררי", "אל"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula

def seen := hits.map fun n => letters (words.getD (n+3) "")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["כי", "הוה", "חזי", "שלך"] ∧
     (words.drop 13).take 4 = ["כי", "הוה", "חזי", "נמלה"]) ∧
    (seen = ["שלך","נמלה"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["משפטיך", "תהום", "רבה"] ∧
     (words.drop 21).take 3 = ["צדקתך", "כהררי", "אל"]) ∧
    (hits.headD 0 < 10 ∧ 10 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 21) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananTwoSightings
