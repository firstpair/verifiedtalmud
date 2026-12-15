import VerifiedTalmud.Catalog
/-! 46b:1. Model the two opinions in this specific stage of the discussion, leaving later rulings aside. Compare the two requirements with all other prerequisites held fixed. -/
namespace Talmud.TheDisputedSingleActOfConversion
open Catalog

def words : List String := ["בטבל", "ולא", "מל", "כולי", "עלמא", "לא", "פליגי", "דמהני", "כי", "פליגי", "במל", "ולא", "טבל", "רבי", "אליעזר", "יליף", "מאבות", "ורבי", "יהושע", "באבות", "נמי", "טבילה", "הוה"]

abbrev actSufficient (eliezer immersed circumcised : Bool) := immersed || (eliezer && circumcised)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 8 = ["בטבל", "ולא", "מל", "כולי", "עלמא", "לא", "פליגי", "דמהני"]) ∧
    (actSufficient e true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (i c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 15 = ["כי", "פליגי", "במל", "ולא", "טבל", "רבי", "אליעזר", "יליף", "מאבות", "ורבי", "יהושע", "באבות", "נמי", "טבילה", "הוה"]) ∧
    (actSufficient true i c ≠ actSufficient false i c ↔ i = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.TheDisputedSingleActOfConversion
