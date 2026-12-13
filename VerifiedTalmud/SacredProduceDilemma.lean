import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:7:3. Rabbi Hiyya bar Abba tests eating consecrated sabbatical produce with and without redemption.
MODEL: Track the two objections as a consistency condition for eating. Require redemption and bar the problematic direct use of proceeds absent an intervening exchange. This represents the treasurer’s proposed route, not a general redemption procedure.
-/
namespace Talmud.SacredProduceDilemma
open Catalog

def test (v : Person) (e r d x : Prop) := v=«rabbi-chiyya-b-abba» ∧ ((e → r) ∧ (e ∧ r ∧ d → x))

theorem criterion (e r d x : Prop) (q : test «rabbi-chiyya-b-abba» e r d x) (h : e) (k : d) :
    r ∧ x := by
  simp [test] at * <;> grind

theorem boundary (e r d : Prop) :
    test «rabbi-chiyya-b-abba» e r d True ∧ ¬test «rabbi-chiyya-b-abba» e r d False ↔ e ∧ r ∧ d := by
  simp [test] at * <;> grind

end Talmud.SacredProduceDilemma
