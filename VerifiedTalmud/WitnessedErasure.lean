import VerifiedTalmud.Catalog
/-! 164a:3. The necessary condition on signatures on an erasure. -/
namespace Talmud.WitnessedErasure
open Catalog

def words : List String := ["אמר", "אביי", "קסבר", "רב", "אין", "העדים", "חותמין", "על", "המחק", "אלא", "אם", "כן", "נמחק", "בפניהם"]

def condition (a b : Person) (sign watch : Prop) := (a,b) = («abaye»,«rav») ∧ (sign → watch)
theorem contra {s w : Prop} (h : condition «abaye» «rav» s w) (n : ¬ w) : ¬ s := fun t => n (h.2 t)
theorem converse : condition «abaye» «rav» False True ∧ words.drop 12 = ["נמחק","בפניהם"] := by
  exact ⟨by simp [condition],by decide⟩

end Talmud.WitnessedErasure
