import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 3b:2-4. The Gemara explains why the four-by-four permanent dwelling criterion does not require Rabbi’s stricter attribution for a temporary dwelling.
MODEL: Apply the shared size criterion to rectangular permanent dwellings using side lengths, not area.
-/
namespace Talmud.DwellingSides
open Catalog

def test (v : Person) (width depth : Nat) := v=«rabi» ∧ 4≤width ∧ 4≤depth

theorem shortage (w d n : Nat) :
    test «rabi» (w+n) (d+n) ↔ 4-min w d≤n := by
  simp [test] at * <;> omega

theorem nontransfer (n : Nat) (h : 16≤n) :
    16≤1*n ∧ ¬test «rabi» 1 n := by
  simp [test] at * <;> omega

end Talmud.DwellingSides
