import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 12:1:5. Eleazar son of Simeon contrasts lamp arms and a rod. The objection cites digging. Samuel bar Yudan distinguishes duration.
MODEL: fit classifiers to the three examples only.
-/
namespace Talmud.DownwardBuilding
open Catalog

def fits (v : Person) (rule : Bool → Bool → Prop) :=
  v = «rabbi-elazar-b-shimon» ∧ rule false true ∧ ¬ rule true false
def tested (v : Person) (rule : Bool → Bool → Prop) :=
  fits v rule ∧ rule true true

theorem directionFails :
    ¬∃ f : Bool → Prop, tested «rabbi-elazar-b-shimon» (fun d _ => f d) := by
  unfold tested fits
  grind

theorem durationUnique (f : Bool → Prop) :
    tested «rabbi-elazar-b-shimon» (fun _ permanent => f permanent) ↔
      ∀ b, f b ↔ b=true := by
  simp [tested,fits]
  grind

theorem missingCase (p : Prop) :
    ∃ f, tested «rabbi-elazar-b-shimon» f ∧ (f false false ↔ p) := by
  exact ⟨fun down lasting => lasting=true ∨ (down=false ∧ p),by simp [tested,fits]⟩

end Talmud.DownwardBuilding
