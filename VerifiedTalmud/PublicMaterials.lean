import VerifiedTalmud.Catalog

namespace Talmud.PublicMaterials
open Catalog

/- SOURCE: Jerusalem Shekalim 4:1:1–2.
MODELING: Compare Aḥa’s attribution to Yose alone with the enabling-materials distinction reported in Ila’s name. Only voluntary items handed over to the public. No inference from later observance to ownership. -/

inductive Item where | wood | tunic | offering
def permits (broad : Prop) (who : Person) (item : Item) :=
  who = «rabbi-yose-b-chalafta» ∨ (broad ∧ item ≠ .offering)
def teaching (source : Person) (p : Person → Item → Prop) :=
  source = «rabbi-ila-jerusalem» ∧ p = permits True

theorem difference {p} (h : teaching «rabbi-ila-jerusalem» p) (who : Person) (x : Item) :
    p who x ∧ ¬ permits False who x ↔ who ≠ «rabbi-yose-b-chalafta» ∧ x ≠ .offering := by
  rw [h.2]
  by_cases e : who = «rabbi-yose-b-chalafta» <;> simp [permits,e]

theorem twoExamples {p} (h : teaching «rabbi-ila-jerusalem» p) (who : Person) :
    p who .wood ∧ p who .tunic := by
  rw [h.2]
  simp [permits]

theorem notDecisive {p} (h : teaching «rabbi-ila-jerusalem» p) (x : Item) :
    p «rabbi-yose-b-chalafta» x ↔ permits False «rabbi-yose-b-chalafta» x := by
  rw [h.2]
  simp [permits]

def remembered (ancestor : Person) (postponed began finished : Prop) :=
  ancestor = «senaah-b-benjamin» ∧ postponed ∧ began ∧ ¬ finished

theorem completionTest (p b f : Prop) (h : remembered «senaah-b-benjamin» p b f) :
    ¬ (p → (b ↔ f)) := by
  exact fun test => h.2.2.2 ((test h.2.1).mp h.2.2.1)

end Talmud.PublicMaterials
