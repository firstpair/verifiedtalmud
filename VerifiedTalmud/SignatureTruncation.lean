import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SignatureTruncation
open Catalog
set_option autoImplicit false

def delegation (p : Person) (n s : Nat) := p=«rava» ∧ (s≤n ∧ 2≤s)

def attribution5 : List String := ["אתקין", "רב", "יהודה", "בגיטא", "דכולכם", "כתובו", "או", "כולכון", "או", "כל", "חד", "וחד", "מינכון", "חתומו", "או", "כולכון", "או", "כל", "תרי", "מינכון", "אובילו", "או", "כולכון", "או", "כל", "חד", "וחד", "מינכון"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem omission (n s : Nat) (h : delegation «rava» n s) (k : s<n) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (3≤n ∧ n-s≤n-2) := by
  refine ⟨by decide, ?_⟩
  unfold delegation at *
  grind

theorem robust (n m : Nat) (h : 2≤n) (k : m≤n) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((delegation «rava» n (n-m) ↔ m≤n-2)) := by
  refine ⟨by decide, ?_⟩
  unfold delegation at *
  grind

end Talmud.SignatureTruncation
