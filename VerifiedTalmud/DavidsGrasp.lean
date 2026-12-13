import VerifiedTalmud.Catalog
/-! 22b:11. INFERENCE Read the minimum implied by Rabbi Abbahu’s grasp argument separately from the special parental rule. Units are whole handbreadths for this model. -/
namespace Talmud.DavidsGrasp
open Catalog

def graspText : List String := ["א\"ר", "אבהו", "מאי", "קרא", "(שמואל", "ב", "א,", "יא)", "ויחזק", "דוד", "בבגדיו", "ויקרעם", "ואין", "אחיזה", "פחות", "מטפח"]

def support (reader subject : Person) (grip tear : Nat) :=
  reader = «rabbi-abahu» ∧ subject = «king-david» ∧ 1 ≤ grip ∧ grip ≤ tear

theorem sharp (n : Nat) : (∀ g t, support «rabbi-abahu» «king-david» g t → n ≤ t) ↔ n ≤ 1 := by
  constructor
  · intro h; exact h 1 1 ⟨rfl,rfl,by decide,by decide⟩
  · rintro h g t ⟨_,_,a,b⟩; omega

theorem possible (t : Nat) : (∃ g, support «rabbi-abahu» «king-david» g t) ↔ 0 < t := by
  constructor
  · rintro ⟨g,_,_,a,b⟩; omega
  · intro h; exact ⟨1,rfl,rfl,by decide,by omega⟩

end Talmud.DavidsGrasp
