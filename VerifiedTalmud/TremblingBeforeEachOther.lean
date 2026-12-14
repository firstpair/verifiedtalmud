import VerifiedTalmud.Catalog
/-! 67a:4. Value 1 marks mastery of taught traditions and value 2 sharp analysis. Rav Sheshet trembled at Rav Ḥisda’s analysis, a different strength from his own. -/
namespace Talmud.TremblingBeforeEachOther
open Catalog

def words : List String := ["רב", "חסדא", "ורב", "ששת", "כי", "פגעי", "בהדי", "הדדי", "רב", "חסדא", "מרתען", "שיפוותיה", "ממתנייתא", "דרב", "ששת", "ורב", "ששת", "מרתע", "כוליה", "גופיה", "מפלפוליה", "דרב", "חסדא"]

def strength (p : Person) : Nat := if p = «rav-sheshet» then 1 else if p = «rav-chisda» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "ורב"]) else
  if p = «rav-sheshet» then decide ((words.drop 3).take 1 = ["ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 7 = ["רב", "חסדא", "מרתען", "שיפוותיה", "ממתנייתא", "דרב", "ששת"]) ∧
    (strength «rav-sheshet» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 8 = ["ורב", "ששת", "מרתע", "כוליה", "גופיה", "מפלפוליה", "דרב", "חסדא"]) ∧
    (strength «rav-chisda» = 2 ∧ strength «rav-chisda» ≠ strength «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TremblingBeforeEachOther
