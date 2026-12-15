import VerifiedTalmud.Catalog
/-! 38a:19. Use a common size scale and inclusive thresholds for loss of tent impurity. Model the hypothetical objection to Rabbi Meir. Apply the objector’s exhaustiveness premise to the case of a hole exactly the size of the drill. -/
namespace Talmud.TheDrillAndTheListOfLeniencies
open Catalog

def words : List String := ["ולרבי", "מאיר", "מי", "ניחא", "הוה", "ליה", "מקולי", "ב\"ש", "ומחומרי", "ב\"ה", "ואנן", "דתנן", "תנן", "דלא", "תנן", "לא", "תנן"]

abbrev divergence (drill sela hole : Nat) : Prop := drill ≤ hole ∧ hole < sela

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ולרבי", "מאיר"]) else
  false

theorem textualCase (d s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["ולרבי", "מאיר", "מי", "ניחא"] ∧
     (words.drop 4).take 6 = ["הוה", "ליה", "מקולי", "ב\"ש", "ומחומרי", "ב\"ה"]) ∧
    ((∃ h, divergence d s h) ↔ d < s) := by
  refine ⟨by decide, ?_⟩
  unfold divergence; constructor; · rintro ⟨h, a, b⟩; omega
  · intro hd; exact ⟨d, Nat.le_refl d, hd⟩

theorem consequence (d s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 7 = ["ואנן", "דתנן", "תנן", "דלא", "תנן", "לא", "תנן"]) ∧
    (¬ divergence d s d → s ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold divergence; omega

end Talmud.TheDrillAndTheListOfLeniencies
