import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WrappedBirthOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (f s : Nat) (b : Prop) := p=«rav-pappa» ∧ ((b → s<f) ∧ (¬b → f<s))

def attribution6 : List String := ["אמר", "רבי", "ירמיה", "שאם", "תלד", "ולד", "בהיותה", "עובדת", "כוכבים", "וסנדל", "לאחר", "שנתגיירה", "דמייתא", "קרבן", "אסנדל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution6.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem conversion (f s c : Nat) (b : Prop) (k : order «rav-pappa» f s b) (l : f<c) (m : c<s) : (participant «rabbi-yirmeyah» = true) ∧
    (¬b ∧ f+2≤s) := by
  refine ⟨by decide, ?_⟩
  unfold order at *
  grind

theorem interval (f s : Nat) (b : Prop) (k : order «rav-pappa» f s b) (l : b) : (participant «rabbi-yirmeyah» = true) ∧
    (s<f ∧ ¬(∃ c : Nat, f<c ∧ c<s) ∧ (s+1=f → ¬∃ c : Nat, s<c ∧ c<f)) := by
  refine ⟨by decide, ?_⟩
  unfold order at *
  grind

end Talmud.WrappedBirthOrder
