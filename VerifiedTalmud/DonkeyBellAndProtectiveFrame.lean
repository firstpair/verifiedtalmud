import VerifiedTalmud.Catalog
/-! 54b:6–7. Separate possible sound from the appearance of travel to a fair. Model the stated purpose of preventing renewed chafing. A purpose alone does not establish permission. -/
namespace Talmud.DonkeyBellAndProtectiveFrame
open Catalog

def paragraph6 : List String := ["ולא", "בזוג", "אע\"פ", "שהוא", "פקוק:", "משום", "דמיחזי", "כמאן", "דאזיל", "לחינגא:"]
def paragraph7 : List String := ["ולא", "בסולם", "שבצוארו:", "א\"ר", "הונא", "בי", "לועא", "למאי", "עבדי", "ליה", "להיכא", "דאית", "ליה", "מכה", "דלא", "הדר", "חייך", "ביה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev bellConcerns (plugged fairAppearance : Bool) := (!plugged, fairAppearance)
abbrev protectivePurpose (wound chafingRisk : Bool) := wound && chafingRisk

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 14).take 1 = ["הונא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["ולא", "בזוג", "אע\"פ", "שהוא", "פקוק:"] ∧
     (words.drop 5).take 5 = ["משום", "דמיחזי", "כמאן", "דאזיל", "לחינגא:"]) ∧
    ((bellConcerns p true).2 = true ∧ ((bellConcerns p true).1 = false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 3 = ["הונא", "בי", "לועא"] ∧
     (words.drop 20).take 8 = ["להיכא", "דאית", "ליה", "מכה", "דלא", "הדר", "חייך", "ביה:"]) ∧
    (protectivePurpose w true ≠ protectivePurpose w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DonkeyBellAndProtectiveFrame
