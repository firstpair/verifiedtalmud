import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:1:4. Ishmael counts seven years of conquest and seven of division. Phineas son of Abun proposes a frequency rationale, partly restored in brackets.
MODEL: Compare independent exclusions, not positive authorizations. Years numbered from one. Treat frequency during fourteen years as the restored premise only.
-/
namespace Talmud.EntryInterval
open Catalog

def excludes (v : Person) (year : Nat) (frequent : Prop) :=
  if v = «rabbi-yishmael-b-elisha» then year ≤ 7+7 else frequent

theorem initial (y : Nat) (f : Prop) (h : y ≤ 14) (k : f) :
    excludes «rabbi-yishmael-b-elisha» y f ∧ excludes «rebbi-phineas-b-rebbi-abun» y f := by
  simp [excludes,h,k]

theorem divergence (y : Nat) (f : Prop) :
    (excludes «rebbi-phineas-b-rebbi-abun» y f ∧ ¬ excludes «rabbi-yishmael-b-elisha» y f)
    ↔ 15 ≤ y ∧ f := by
  simp [excludes, «rabbi-yishmael-b-elisha», «rebbi-phineas-b-rebbi-abun»]
  grind

theorem boundary (f : Prop) :
    excludes «rabbi-yishmael-b-elisha» 14 f ∧ ¬ excludes «rabbi-yishmael-b-elisha» 15 f ∧
    (excludes «rebbi-phineas-b-rebbi-abun» 14 f ↔ excludes «rebbi-phineas-b-rebbi-abun» 15 f) := by
  simp [excludes, «rabbi-yishmael-b-elisha», «rebbi-phineas-b-rebbi-abun»]

end Talmud.EntryInterval
