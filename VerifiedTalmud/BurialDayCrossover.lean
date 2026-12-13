import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:3:4. Rabbi’s initially reported interval ends at burial and the Sages’ at day’s end. A later report limits the former.
MODEL: Compare the initial accounts only with half-open intervals beginning at death. The later twilight explanation warns against inferring equivalence.
-/
namespace Talmud.BurialDayCrossover
open Catalog

def test (v : Person) (d : Prop) (b e t : Nat) := v=«rabi» ∧ ((¬d ∧ t<b) ∨ (d ∧ t<e))

theorem criterion (b e t : Nat) :
    test «rabi» False b e t ∧ ¬test «rabi» True b e t ↔ e≤t ∧ t<b := by
  simp [test] at * <;> grind

theorem boundary (b e : Nat) :
    (∀ t, test «rabi» True b e t → test «rabi» False b e t) ↔ e≤b := by
  constructor
  · intro h
    have k := h b
    simp [test] at k <;> omega
  · intro h t
    simp [test] <;> omega

end Talmud.BurialDayCrossover
