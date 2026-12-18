import VerifiedTalmud.Catalog
/-! 47b:1. His days refers back to Yoḥanan the High Priest at 47a:20. Track smiths working in Jerusalem on intermediate days separately from whether an inquiry into tithing is required. Changing the era alone leaves that second coordinate unchanged. Use the aligned explanation of general care with tithes for this report. The two flags represent whether the hammer sounds and whether inquiry is needed. -/
namespace Talmud.TheHammerAndTheDemaiInquiry
open Catalog

def words : List String := ["עד", "ימיו", "היה", "פטיש", "מכה", "בירושלים", "ובימיו", "א\"צ", "לשאול", "על", "הדמאי"]

abbrev practice1473 (era careful : Bool) := (!era,!careful)

def inPassage (p : Person) : Bool :=
  if p = «yochanan-the-high-priest» then decide ((words.drop 0).take 2 = ["עד", "ימיו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 0).take 6 = ["עד", "ימיו", "היה", "פטיש", "מכה", "בירושלים"]) ∧
    ((practice1473 false c).1 ≠ (practice1473 true c).1 ∧ (practice1473 false c).2 = (practice1473 true c).2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e c : Bool) :
    (inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 6).take 5 = ["ובימיו", "א\"צ", "לשאול", "על", "הדמאי"]) ∧
    (practice1473 e c = (false,false) ↔ e = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.TheHammerAndTheDemaiInquiry
