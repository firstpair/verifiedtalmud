import VerifiedTalmud.Catalog
/-! 32a:8. Compare intervals for a bird. Model the duration, with no assumption that the two benchmarks must differ. -/
namespace Talmud.TwoIntervalStandards
open Catalog

def limit (p : Person) (bird animal : Nat) := if p = «rav» then bird else animal
def reaches (p : Person) (b a t : Nat) := limit p b a ≤ t


theorem gap (b a t : Nat) :
    (reaches «rav» b a t ∧ ¬ reaches «shmuel-(amora)» b a t) ↔ b ≤ t ∧ t < a := by simp [reaches,limit,«rav»,«shmuel-(amora)»]

theorem agreement (b a : Nat) :
    (∀ t, reaches «rav» b a t ↔ reaches «rabbi-yochanan-b-napacha» b a t) ↔ b = a := by simp [reaches, limit, «rav», «rabbi-yochanan-b-napacha»]; constructor <;> intro h; exact Nat.le_antisymm ((h a).mpr (by omega)) ((h b).mp (by omega)); simp [h]

theorem transmission (b a t : Nat) :
    reaches «shmuel-(amora)» b a t ↔ reaches «rabbi-yochanan-b-napacha» b a t := by simp [reaches,limit,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»,«rav»]

end Talmud.TwoIntervalStandards
