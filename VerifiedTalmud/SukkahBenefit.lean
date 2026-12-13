import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 16b:6. Rava challenges Abaye's use of benefit language.
MODEL: test the reach of two phrasings for obligatory dwelling alone.
Do not extend to incidental pleasures or other obligations.
-/
namespace Talmud.SukkahBenefit
open Catalog

def reaches (view : Person) (countsAsBenefit : Prop) :=
  (view = «abaye» ∧ countsAsBenefit) ∨ view = «rava»

def oathReport (transmitter source : Person) (blocks : Prop) :=
  transmitter = «rebbi-tavyome» ∧ source = «shmuel-(amora)» ∧ ¬blocks

theorem distinction (b : Prop) :
    ¬(reaches «abaye» b ↔ reaches «rava» b) ↔ ¬b := by
  simp [reaches,«abaye»,«rava»]

theorem contrast (b o : Prop) (h : oathReport «rebbi-tavyome» «shmuel-(amora)» o) :
    (¬(reaches «abaye» b ↔ o) ↔ b) ∧ ¬(reaches «rava» b ↔ o) := by
  simp [reaches,«abaye»,«rava»,h.2]

theorem robust (teacher : Person) :
    (∀ b, reaches teacher b) ↔ teacher = «rava» := by
  constructor
  · intro h
    simpa [reaches] using h False
  · exact fun e _ => Or.inr e

end Talmud.SukkahBenefit
