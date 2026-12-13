import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:3:4. Joshua’s exception is tested against the claim that fenugreek need not be weeded.
MODEL: Distinguish an interest in grass once uprooted from an interest in growing it. Consider only the proposed explanation before the vineyard objection.
-/
namespace Talmud.FenugreekGrass
open Catalog

def fits (sourceView : Person) (growing removed : Prop) :=
  sourceView=«joshua» ∧ (growing ∨ removed) ∧ ¬growing

theorem need (g r : Prop) :
    fits «joshua» g r ↔ ¬g ∧ r := by
  simp [fits]; grind

theorem collapsed (g r : Prop) (h : r→g) :
    ¬fits «joshua» g r := by
  rw [need]; grind

end Talmud.FenugreekGrass
