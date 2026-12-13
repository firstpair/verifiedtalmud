import VerifiedTalmud.Catalog

namespace Talmud.AvDeliverance
open Catalog

/- SOURCE: Taanit 30b:9–13.
MODELING: Compare the scope of two generation-limited explanations, without identifying the generations historically. Ulla’s pilgrimage explanation is a separate report. The last calculation tests removal of one obstacle only. -/

def restriction (p : Person) (generation : Nat) :=
  (p = «shmuel-(amora)» ∨ p = «rav») ∧ generation = 0

theorem limited (i j : Nat) :
    (restriction «shmuel-(amora)» i ↔ restriction «rav» j) ↔
    (i = 0 ↔ j = 0) := by
  simp [restriction]

theorem descendants (i j : Nat) :
    ¬ restriction «shmuel-(amora)» (i+1) ∧ ¬ restriction «rav» (j+1) := by
  simp [restriction]

def removed (via earlier later : Person) (blocked other before after : Prop) :=
  via = «ulla» ∧ earlier = «yerovam-(son-of-nebat)» ∧ later = «hosea-the-son-of-elah» ∧
  (before ↔ ¬ blocked ∧ ¬ other) ∧ (after ↔ ¬ other)

theorem pilgrimage {b o x y}
    (h : removed «ulla» «yerovam-(son-of-nebat)» «hosea-the-son-of-elah» b o x y) :
    (y ∧ ¬ x ↔ b ∧ ¬ o) ∧ (x → y) := by
  rw [h.2.2.2.1,h.2.2.2.2]
  by_cases p : o <;> simp [p]

theorem noGuarantee :
    removed «ulla» «yerovam-(son-of-nebat)» «hosea-the-son-of-elah» True True False False := by
  simp [removed]

end Talmud.AvDeliverance
