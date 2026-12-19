import VerifiedTalmud.Catalog
/-! 20a:21. The question spans the folio break. In Rav Dimi of Neharde’a’s account, delaying despite a visible moon can conflict with independent sightings. Model perceived inconsistency alone. A reported sighting can be limited to a few observers, so failure to see the moon is not itself the modeled contradiction. -/
namespace Talmud.MoonWitnessAppearanceOfFalsehood
open Catalog

def words : List String := ["מ\"ט"]

def context20ap20 : List String := ["רב", "דימי", "מנהרדעא", "מתני", "איפכא", "מאיימין", "על", "העדים", "על", "החדש", "שלא", "נראה", "בזמנו", "לקדשו", "ואין", "מאיימין", "על", "העדים", "על", "החדש", "שנראה", "בזמנו", "לעברו"]
def context20bp1 : List String := ["האי", "מיחזי", "כשקרא", "האי", "לא", "מיחזי", "כשקרא"]
def conspicuous (visible delayed : Bool) := visible && delayed
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-of-nehardea» then decide ((context20ap20.drop 0).take 3 = ["רב", "דימי", "מנהרדעא"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 0).take 1 = ["מ\"ט"]) ∧
    (((context20ap20.drop 14).take 9 = ["ואין", "מאיימין", "על", "העדים", "על", "החדש", "שנראה", "בזמנו", "לעברו"] ∧ (context20bp1.drop 0).take 7 = ["האי", "מיחזי", "כשקרא", "האי", "לא", "מיחזי", "כשקרא"]) ∧ (conspicuous true true = true ∧ conspicuous false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (visible delayed : Bool) :
    (inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 0).take 1 = ["מ\"ט"]) ∧
    (((context20ap20.drop 14).take 9 = ["ואין", "מאיימין", "על", "העדים", "על", "החדש", "שנראה", "בזמנו", "לעברו"] ∧ (context20bp1.drop 0).take 7 = ["האי", "מיחזי", "כשקרא", "האי", "לא", "מיחזי", "כשקרא"]) ∧ (conspicuous visible delayed = true ↔ visible = true ∧ delayed = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases visible <;> cases delayed <;> decide

end Talmud.MoonWitnessAppearanceOfFalsehood
