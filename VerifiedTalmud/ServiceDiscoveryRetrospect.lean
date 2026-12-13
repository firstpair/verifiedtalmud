import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 11b:14. Rabbi Eliezer and Rabbi Yehoshua disagree over earlier offerings after previously unknown disqualification becomes known.
MODEL: Count invalidated offerings among those already made on the stated facts. No conclusion about the suggested parallel to another dispute.
-/
namespace Talmud.ServiceDiscoveryRetrospect
open Catalog

def test (v : Person) (n x : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ x=n ∨ v=«rabbi-yehoshua-b-hananyah» ∧ x=0

theorem criterion (n x y : Nat) (q : test «rabbi-eliezer-b-hyrcanus» n x) (h : test «rabbi-yehoshua-b-hananyah» n y) :
    (x=y ↔ n=0) ∧ x-y=n := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (n x m y : Nat) (q : test «rabbi-eliezer-b-hyrcanus» n x) (p : test «rabbi-yehoshua-b-hananyah» m y) (r : 0<m) :
    test «rabbi-eliezer-b-hyrcanus» (n+m) (x+y) ↔ False := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.ServiceDiscoveryRetrospect
