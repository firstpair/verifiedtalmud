import VerifiedTalmud.Catalog
/-! 5b:4. A true flag means the object has a fixed valuation in the Torah. A vessel has none. The explanation rests on the speaker knowing that a vessel has no valuation. -/
namespace Talmud.VesselValuationVow
open Catalog

def words : List String := ["הא", "אמרה", "רב", "חדא", "זימנא", "דאמר", "רב", "גידל", "אמר", "רב", "האומר", "ערך", "כלי", "עלי", "נותן", "דמיו", "מהו", "דתימא", "התם", "הוא", "דיודע", "שאין", "ערך", "לכלי", "וגמר", "ואמר", "לשם", "דמים"]

abbrev paysValue (hasValuation : Bool) := !hasValuation

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 7).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["גידל", "אמר", "רב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["האומר", "ערך", "כלי", "עלי", "נותן", "דמיו"]) ∧
    (paysValue false = true ∧ (paysValue h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 8 = ["דיודע", "שאין", "ערך", "לכלי", "וגמר", "ואמר", "לשם", "דמים"]) ∧
    (paysValue a = paysValue b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VesselValuationVow
