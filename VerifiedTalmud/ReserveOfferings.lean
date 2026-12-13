import VerifiedTalmud.Catalog
/-! Temurah 24a:2–8. DISPUTE: the extra offering was set aside
as insurance or in place of a lost animal. MODEL: distinguish the three
candidate views on just these two cases after atonement. The last two
paragraphs supply competing explanations, not a new assignment. -/
namespace Talmud.ReserveOfferings
open Catalog

inductive View | sages | rebbi | shimon deriving DecidableEq
inductive Reason | lost | insurance deriving DecidableEq
def graze (v : View) (r : Reason) := v=.sages ∨ (v=.rebbi ∧ r=.insurance)
def view (p : Person) (v : View) :=
  (p=«rabi» ∧ v=.rebbi) ∨ (p=«shimon-bar-yochai» ∧ v=.shimon)
def explains (p : Person) (v : View) :=
  p=«rabbi-oshaya» ∧ graze v .insurance ∧ ¬graze v .lost

theorem monotone (v : View) (h : graze v .lost) : graze v .insurance := by
  cases v <;> simp_all [graze]

theorem discriminate (v : View) :
    explains «rabbi-oshaya» v ↔ view «rabi» v := by
  cases v <;> unfold explains graze view <;> decide

theorem excluded (v : View) (h : view «shimon-bar-yochai» v) : ¬graze v .insurance := by
  cases v <;> revert h <;> unfold view graze <;> decide

theorem insufficient : graze .sages .insurance ∧ graze .rebbi .insurance ∧
    ¬explains «rabbi-oshaya» .sages ∧ explains «rabbi-oshaya» .rebbi := by
  unfold explains graze
  decide

theorem identify (v w : View) (h : ∀ r, graze v r ↔ graze w r) : v=w := by
  have i := h .insurance
  have l := h .lost
  clear h
  cases v <;> cases w <;> simp_all [graze]

end Talmud.ReserveOfferings
