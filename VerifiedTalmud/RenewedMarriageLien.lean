import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 8:11:2. Zeira reports that on remarriage a renewed contract shifts the lien from the first estate to the present husband’s assets.
MODEL: Compare full coverage by the named pool only. Ignore other debts, priority and collection procedure.
-/
namespace Talmud.RenewedMarriageLien
open Catalog

def test (v : Person) (renewed : Prop) (first present debt : Nat) := v=«rav-zera» ∧ (renewed ∧ debt≤present ∨ ¬renewed ∧ debt≤first)

theorem criterion (f p d : Nat) :
    test «rav-zera» True f p d ∧ ¬test «rav-zera» False f p d ↔ f<d ∧ d≤p := by
  simp [test] at * <;> grind

theorem boundary (f p : Nat) :
    (∀ d, test «rav-zera» False f p d ↔ test «rav-zera» True f p d) ↔ f=p := by
  constructor
  · intro h
    have a := h f
    have b := h p
    simp [test] at * <;> omega
  · intro h d
    simp [test,h]

end Talmud.RenewedMarriageLien
