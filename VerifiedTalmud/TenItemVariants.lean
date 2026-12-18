import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TenItemVariants
open Catalog

/- SOURCE: Avodah Zarah 29a:8.
MODELING: Compare the textual list of ten with the two optional additions. Each marker is zero or one. Joint counting is a hypothetical union, not a health recommendation. -/

def inventory (nuts : Nat) (cucumbers : Nat) (total : Nat) := nuts≤1 ∧ cucumbers≤1 ∧ total=10+nuts+cucumbers

def attribution8 : List String := ["עשרה", "דברים", "מחזירין", "את", "החולה", "לחליו", "וחליו", "קשה", "אלו", "הן", "האוכל", "בשר", "שור", "שומן", "בשר", "צלי", "בשר", "ציפרים", "וביצה", "צלויה", "ושחלים", "ותגלחת", "ומרחץ", "וגבינה", "וכבד", "וי\"א", "אף", "אגוזים", "וי\"א", "אף", "קשואין", "תנא", "דבי", "רבי", "ישמעאל", "למה", "נקרא", "שמן", "קשואין", "מפני", "שהן", "קשין", "לכל", "גופו", "של", "אדם", "כחרבות:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution8.drop 32).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem variantAmbiguity (nuts : Nat) (cucumbers : Nat) (total : Nat) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (inventory nuts cucumbers total → (total=11 ↔ nuts≠cucumbers)) := by
  refine ⟨by decide, ?_⟩
  unfold inventory at *
  grind

theorem combiningLists (nuts : Nat) (cucumbers : Nat) (total : Nat) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (inventory nuts cucumbers total → 11<total → nuts=1 ∧ cucumbers=1 ∧ total=12) := by
  refine ⟨by decide, ?_⟩
  unfold inventory at *
  grind

end Talmud.TenItemVariants
