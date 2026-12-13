import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 3:9:5. Yose distinguishes Moses’ initial urgency from the later choice of priorities at the inn.
MODEL: Keep the travel decision and the order of tasks at lodging as independent variables. The model concerns narrative responsibility only.
-/
namespace Talmud.LodgingOrder
open Catalog

def explanation (v : Person) (delay direct firstLodging : Prop) :=
  v=«moses» ∧ ¬delay ∧ direct ∧ firstLodging

theorem separate (d t : Prop) :
    (∃ b, explanation «moses» d t b) ↔ ¬d ∧ t := by
  exact ⟨fun ⟨_,h⟩ => ⟨h.2.1,h.2.2.1⟩,fun h => ⟨True,rfl,h.1,h.2,trivial⟩⟩

theorem cannotInfer :
    ¬(∀ d t b, explanation «moses» d t b → b → d) := by
  intro h; exact h False True True (by simp [explanation]) trivial

end Talmud.LodgingOrder
