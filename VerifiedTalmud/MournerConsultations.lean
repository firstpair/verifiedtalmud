import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:7:2. Two reports assign Rabbi Ammi’s seven-day ruling to Rabbi Ḥiyya bar Abba and to Reish Lakish. The response proposes distinct incidents.
MODEL: Represent a consultation by an incident identifier and its single respondent. This tests one possible reconciliation without proving the incidents were distinct.
-/
namespace Talmud.MournerConsultations
open Catalog

def test (v : Person) (first second event : Nat) := (v=«rabbi-chiyya-b-abba» ∧ first=event) ∨ (v=«rabbi-shimon-b-lakish» ∧ second=event)

theorem criterion (a b : Nat) :
    (∃ e, test «rabbi-chiyya-b-abba» a b e ∧ test «rabbi-shimon-b-lakish» a b e) ↔ a=b := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-shimon-b-lakish»] <;> grind

theorem boundary (a b : Nat) (f : Nat → Person) (p : f a=«rabbi-chiyya-b-abba») (q : f b=«rabbi-shimon-b-lakish») (e : Nat) (k : test «rabbi-chiyya-b-abba» a b e ∨ test «rabbi-shimon-b-lakish» a b e) :
    (test «rabbi-chiyya-b-abba» a b e ↔ f e=«rabbi-chiyya-b-abba») ∧ (test «rabbi-shimon-b-lakish» a b e ↔ f e=«rabbi-shimon-b-lakish») := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.MournerConsultations
