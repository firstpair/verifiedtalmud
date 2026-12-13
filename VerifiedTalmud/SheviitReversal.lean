import VerifiedTalmud.Catalog

namespace Talmud.SheviitReversal
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:8.
MODELING: Focus on the reported residue dispute and the question about reversing it for the egg. The comparison is an added premise, not an independent report. Leave the unqualified Ḥanina without a biographical assignment. -/

inductive Residue where | wick | fire | oil
def report (p : Person) (may : Residue → Prop) :=
  (p = «rav» ∧ ∀ x, ¬ may x) ∨ (p = «rabbi-yochanan-b-napacha» ∧ ∀ x, may x)
def compareEgg (may : Residue → Prop) (egg : Prop) := ∀ x, may x ↔ egg

theorem disagree {a b : Residue → Prop} (r : report «rav» a)
    (j : report «rabbi-yochanan-b-napacha» b) : ∀ x, ¬ a x ∧ b x := by
  have e : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [report,e,Ne.symm e] at r j
  exact fun x => ⟨r x,j x⟩

theorem stable {a b : Residue → Prop} {e f : Prop} (r : report «rav» a)
    (j : report «rabbi-yochanan-b-napacha» b) (h : compareEgg a e) (k : compareEgg b f) :
    ¬ e ∧ f := by
  have c := disagree r j .wick
  exact ⟨fun yes => c.1 ((h .wick).mpr yes),(k .wick).mp c.2⟩

theorem reversal {a b : Residue → Prop} (r : report «rav» a)
    (j : report «rabbi-yochanan-b-napacha» b) :
    ¬ compareEgg a True ∧ ¬ compareEgg b False := by
  have c := disagree r j .oil
  exact ⟨fun h => c.1 ((h .oil).mpr trivial),fun k => (k .oil).mp c.2⟩

end Talmud.SheviitReversal
