import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 50b:3. Yosef bar Abba transmits a baraita on maintenance tasks across festival and Sabbatical year. Compare 50b:4–10 for the scope and purpose distinctions.
MODEL: Only the four acts of the report, with oil on an existing cut, not on ripening fruit.
-/
namespace Talmud.TreeTreatment
open Catalog

inductive Task where
  | worms | dressing | pruning | oil

def allowed (v : Person) (festival : Bool) (t : Task) :=
  v = «rebbi-yose-b-rebbi-abba» ∧ (t = .oil ∨ (festival = false ∧ (t = .worms ∨ t = .dressing)))

theorem subset (t : Task) (h : allowed «rebbi-yose-b-rebbi-abba» true t) :
    allowed «rebbi-yose-b-rebbi-abba» false t := by
  simp [allowed] at *
  grind

theorem gap (t : Task) :
    (allowed «rebbi-yose-b-rebbi-abba» false t ∧ ¬ allowed «rebbi-yose-b-rebbi-abba» true t)
    ↔ t = .worms ∨ t = .dressing := by
  cases t <;> simp [allowed]

theorem never (t : Task) : (∀ f, ¬ allowed «rebbi-yose-b-rebbi-abba» f t) ↔ t = .pruning := by
  cases t <;> simp [allowed,Bool.forall_bool]

end Talmud.TreeTreatment
