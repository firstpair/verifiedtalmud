import VerifiedTalmud.Catalog
/-! 43b:12. Three contrasting details of the pan. Menahem is attached specifically to the gold color. Model reconstruction from partial observations. Encode light, long and red as true. -/
namespace Talmud.PanDescription
open Catalog

def fitPan (p : Person) (day : Bool) (l h red : Option Bool) :=
  p = «rabbi-menahem» ∧ ∀ b ∈ [l,h,red], ∀ x, b = some x → x = day
theorem ambiguity (l h r : Option Bool) :
    fitPan «rabbi-menahem» true l h r ∧ fitPan «rabbi-menahem» false l h r ↔
    l = none ∧ h = none ∧ r = none := by
  simp only [fitPan,List.forall_mem_cons]
  cases l <;> cases h <;> cases r <;> simp <;> grind
theorem consistent (l h r : Bool) : (∃ d, fitPan «rabbi-menahem» d (some l) (some h) (some r)) ↔
    l = h ∧ h = r := by
  constructor
  · rintro ⟨d,_,f⟩
    exact ⟨(f (some l) (by simp) l rfl).trans (f (some h) (by simp) h rfl).symm,
      (f (some h) (by simp) h rfl).trans (f (some r) (by simp) r rfl).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨l,by simp [fitPan]⟩
theorem redOnly (d : Bool) : fitPan «rabbi-menahem» d none none (some true) ↔ d = true := by
  cases d <;> simp [fitPan] <;> grind

end Talmud.PanDescription
