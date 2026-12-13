import VerifiedTalmud.Catalog
/-! 7:2:54. For rubbing a hide on a post, model the uncontested new case and the dispute referred to for old material. -/
namespace Talmud.LeatherFinish
open Catalog

def liable (reporter : Person) (view : Option Person) (fresh : Prop) :=
  reporter = «rebbi-jehudah-b-levi» ∧ (fresh ∨ view = some «rabbi-eliezer-b-hyrcanus»)

theorem decisive (n : Prop) : (liable «rebbi-jehudah-b-levi» (some «rabbi-eliezer-b-hyrcanus») n ↔ liable «rebbi-jehudah-b-levi» none n) ↔ n := by
  simp [liable]

theorem dispute (n : Prop) : liable «rebbi-jehudah-b-levi» (some «rabbi-eliezer-b-hyrcanus») n ∧ ¬ liable «rebbi-jehudah-b-levi» none n ↔ ¬ n := by
  simp [liable]

end Talmud.LeatherFinish
