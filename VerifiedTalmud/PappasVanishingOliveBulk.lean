import VerifiedTalmud.Catalog
/-! 5b:5. Use a positive threshold measured in fixed small units and start exactly there. Keep the mark fixed and exclude new material. Every later loss leaves the amount below threshold. -/
namespace Talmud.PappasVanishingOliveBulk
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הכא", "בכזית", "מצומצם", "עסקינן", "דסוף", "סוף", "מיחסר", "חסר", "מוטב", "ישרפו", "עליו", "תרומה", "וקדשים", "לפי", "שעה", "ואל", "ישרפו", "עליו", "לעולם"]

abbrev remains (threshold loss : Nat) := threshold - loss

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (t d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 7 = ["בכזית", "מצומצם", "עסקינן", "דסוף", "סוף", "מיחסר", "חסר"]) ∧
    (0 < t → (t ≤ remains t d ↔ d = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold remains; omega

theorem consequence (t d k : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 11 = ["מוטב", "ישרפו", "עליו", "תרומה", "וקדשים", "לפי", "שעה", "ואל", "ישרפו", "עליו", "לעולם"]) ∧
    (0 < t → 0 < d → remains t (d + k) < t) := by
  refine ⟨by decide, ?_⟩
  unfold remains; omega

end Talmud.PappasVanishingOliveBulk
