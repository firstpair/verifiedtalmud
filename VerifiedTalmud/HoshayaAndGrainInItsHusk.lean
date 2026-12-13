import VerifiedTalmud.Catalog
/-! 31a:8. In Rava’s example from Rav Hoshaya, switching from grain brought in with its husk to cleaned grain removes the stated grounds for exemption exactly in the animal-feed case. If the cited case does not apply even though at least one condition holds, exactly one condition failed. This test does not determine liability outside the example. -/
namespace Talmud.HoshayaAndGrainInItsHusk
open Catalog

def words : List String := ["רבא", "אמר", "כי", "הא", "דרב", "הושעיא", "דאמר", "רב", "הושעיא", "מערים", "אדם", "על", "תבואתו", "ומכניסה", "במוץ", "שלה", "כדי", "שתהא", "בהמתו", "אוכלת", "ופטורה", "מן", "המעשר"]

def exampleApplies (husk feed : Bool) := husk && feed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 7).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase (feed : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 13).take 3 = ["ומכניסה", "במוץ", "שלה"] ∧
     (words.drop 16).take 4 = ["כדי", "שתהא", "בהמתו", "אוכלת"]) ∧
    (exampleApplies true feed ≠ exampleApplies false feed ↔ feed = true) := by
  refine ⟨by decide, ?_⟩
  cases feed <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 19).take 4 = ["אוכלת", "ופטורה", "מן", "המעשר"]) ∧
    (((h || f) = true ∧ exampleApplies h f = false) ↔ h ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.HoshayaAndGrainInItsHusk
