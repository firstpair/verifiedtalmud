import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 28b:2-4. The baraita carries both private location and capacity to answer into the doubtful-contact rule.
MODEL: Test only doubts covered by this comparison with the sota.
-/
namespace Talmud.DoubtfulContactGate
open Catalog

def impure (privateDomain aware : Prop) := privateDomain ∧ aware

theorem criterion (p a : Prop) :
    (impure p True ∨ impure True a) ∧ ¬impure p a ↔ ¬(p ↔ a) := by
  simp [impure] at * <;> grind

theorem boundary (p a x y : Prop) (h : impure p a) :
    ¬impure x y ↔ (p ∧ ¬x) ∨ (a ∧ ¬y) := by
  simp [impure] at * <;> grind

/-!
SOURCE: Sotah 28b:5-6. The Gemara asks why Rabbi Yishmael’s reply about priestly marriage answers Rabbi Akiva’s teruma point.
MODEL: Compare the two propositions mentioned in the question. A bridge is a hypothetical implication only. The reply is unresolved on this folio.
-/
def test (v : Person) (teruma priesthood : Prop) := (v=«rabbi-akiva» ∧ teruma) ∨ (v=«rabbi-yishmael-b-elisha» ∧ priesthood)

theorem extraCriterion (t p : Prop) :
    (test «rabbi-yishmael-b-elisha» t p ∧ ¬test «rabbi-akiva» t p) ↔ ¬(p → t) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem extraBoundary (t p : Prop) :
    ((test «rabbi-akiva» t p → test «rabbi-yishmael-b-elisha» t p) ∧ (test «rabbi-yishmael-b-elisha» t p → test «rabbi-akiva» t p)) ↔ ¬((t ∧ ¬p) ∨ (p ∧ ¬t)) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.DoubtfulContactGate
