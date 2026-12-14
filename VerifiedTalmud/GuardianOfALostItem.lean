import VerifiedTalmud.Catalog
/-! 56b:9. The first flag marks the status of a paid bailee, the second negligence. Rabba treats the finder as an unpaid bailee, liable only for negligence. Rav Yosef treats him as a paid bailee, who is liable for theft even without negligence. -/
namespace Talmud.GuardianOfALostItem
open Catalog

def words : List String := ["איתמר", "שומר", "אבידה", "רבה", "אמר", "כשומר", "חנם", "דמי", "רב", "יוסף", "אמר", "כש\"ש", "דמי"]

abbrev liableForTheft (paidStatus negligent : Bool) : Bool := negligent || paidStatus

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 5 = ["רבה", "אמר", "כשומר", "חנם", "דמי"]) ∧
    (liableForTheft false false = false ∧ liableForTheft false true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 3 = ["רב", "יוסף", "אמר"]) ∧
    (liableForTheft true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.GuardianOfALostItem
