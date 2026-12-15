import VerifiedTalmud.Catalog
/-! 78a:1–2. Fix the four-by-four projection and other ladder requirements. Width is measured in arbitrarily small common units. Placement alongside merely broadens the projection in the qualification. -/
namespace Talmud.LadderAgainstTheFourByFourProjection
open Catalog

def paragraph1 : List String := ["זיז", "היוצא", "מן", "הכותל", "ד'", "על", "ד'", "והניח", "עליו", "סולם", "כל", "שהוא", "מיעטו"]
def paragraph2 : List String := ["ולא", "אמרן", "אלא", "דאותביה", "עליה", "אבל", "אותביה", "בהדי'", "ארווחי", "ארוחיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev reduces57 (width : Nat) (against : Bool) := 0 < width ∧ against = true

theorem textualCase (x y : Nat) :
    ((words.drop 0).take 13 = ["זיז", "היוצא", "מן", "הכותל", "ד'", "על", "ד'", "והניח", "עליו", "סולם", "כל", "שהוא", "מיעטו"]) ∧
    (0 < x → 0 < y → (reduces57 x true ↔ reduces57 y true)) := by
  refine ⟨by decide, ?_⟩
  intro hx hy
  simp [reduces57, hx, hy]

theorem consequence (x d : Nat) :
    ((words.drop 15).take 8 = ["אלא", "דאותביה", "עליה", "אבל", "אותביה", "בהדי'", "ארווחי", "ארוחיה"]) ∧
    (¬ reduces57 (x+d) false) := by
  refine ⟨by decide, ?_⟩
  simp [reduces57]

end Talmud.LadderAgainstTheFourByFourProjection
