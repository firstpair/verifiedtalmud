import VerifiedTalmud.Catalog

namespace Talmud.MalkiyuReports
open Catalog
set_option autoImplicit false

inductive Topic where
  | skewer | maids | follicles | forelock | ashes | cheese

def first (sage : Person) (t : Topic) :=
  sage = «rav-malkiyu» ∧ match t with
    | .skewer | .maids | .follicles => True
    | _ => False

def byGenre (reporter sage : Person) (commentary : Topic → Prop) (t : Topic) :=
  reporter = «rav-pappa» ∧ sage = «rav-malkiyu» ∧ ¬commentary t

theorem recover (c : Topic → Prop)
    (agree : ∀ t, t ≠ .maids → (byGenre «rav-pappa» «rav-malkiyu» c t ↔ first «rav-malkiyu» t))
    (differ : ¬(byGenre «rav-pappa» «rav-malkiyu» c .maids ↔ first «rav-malkiyu» .maids)) :
    ∀ t, c t ↔ t ≠ .skewer ∧ t ≠ .follicles := by
  intro t
  by_cases h : t = .maids
  · subst t
    simpa [byGenre,first] using differ
  · specialize agree t h
    cases t <;> simp_all [byGenre, first]

theorem realize :
    ∃ c : Topic → Prop, ∀ t,
      (byGenre «rav-pappa» «rav-malkiyu» c t ↔ first «rav-malkiyu» t) ↔ t ≠ .maids := by
  refine ⟨fun t => t ≠ .skewer ∧ t ≠ .follicles, ?_⟩
  intro t
  cases t <;> simp [byGenre, first]

end Talmud.MalkiyuReports
