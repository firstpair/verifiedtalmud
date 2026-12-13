import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 1:2:2. Eleazar ben Azariah allows three handbreadths up or down or placement on rock.
MODEL: Use unsigned elevations relative to a common datum and compare the cited alternatives only.
-/
namespace Talmud.RaisedOrLowered
open Catalog

def test (v : Person) (ground platform : Nat) (rock : Prop) := v=«rabbi-elazar-b-azaryah» ∧ (ground+3≤platform ∨ platform+3≤ground ∨ rock)

theorem criterion (g p : Nat) :
    test «rabbi-elazar-b-azaryah» g p True ∧ ¬test «rabbi-elazar-b-azaryah» g p False ↔ g≤p+2 ∧ p≤g+2 := by
  simp [test] at * <;> grind

theorem boundary (g p : Nat) :
    test «rabbi-elazar-b-azaryah» g (p+1) False ∧ ¬test «rabbi-elazar-b-azaryah» g p False ↔ p=g+2 := by
  simp [test] at * <;> grind

end Talmud.RaisedOrLowered
