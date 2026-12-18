import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThreeFingerMargin
open Catalog
set_option autoImplicit false

def margin (l r c : Nat) := (3≤l ∧ 3≤r ∧ c=l+r)

def attribution13 : List String := ["ועובד", "כוכבים", "המסתפר", "מישראל", "כיון", "שהגיע", "לבלוריתו", "שומט", "את", "ידו:", "וכמה", "אמר", "רב", "מלכיה", "אמר", "רב", "אדא", "בר", "אהבה", "שלשה", "אצבעות", "לכל", "רוח", "ורוח"]

def participant (p : Person) : Bool :=
  if p = «rav-malkiya» then decide ((attribution13.drop 12).take 2 = ["רב", "מלכיה"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution13.drop 15).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem width (l r c : Nat) (h : margin l r c) : (participant «rav-malkiya» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (6≤c ∧ (c=6 → l=r)) := by
  refine ⟨by decide, ?_⟩
  unfold margin at *
  grind

theorem asymmetric (l r c : Nat) (h : margin l r c) : (participant «rav-malkiya» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (c-6=(l-3)+(r-3) ∧ (l>3 → c>6)) := by
  refine ⟨by decide, ?_⟩
  unfold margin at *
  grind

end Talmud.ThreeFingerMargin
