import VerifiedTalmud.Catalog
/-! 7a:1–2. Spot 0 is the diagonal across the end of the furrow-shaped gap, spot 1 the end of a standing wall opposite the wall that projects. Rav was silent at the proposal of spot 0. Shmuel citing Levi, and the study hall, place it opposite the projecting wall. Levi here is the Amora Levi, taken as Levi ben Sisi by the project’s convention. -/
namespace Talmud.BoardOppositeTheProjectingWall
open Catalog

def paragraph1 : List String := ["ויעמידנו", "כנגד", "ראש", "תור", "שתיק", "רב"]
def paragraph2 : List String := ["איתמר", "נמי", "אמר", "שמואל", "משמיה", "דלוי", "מעמידו", "כנגד", "היוצא", "וכן", "מורין", "בי", "מדרשא", "מעמידו", "כנגד", "היוצא"]

def words : List String := paragraph1 ++ paragraph2
abbrev proposed (spot : Nat) : Bool := spot == 0
abbrev ruled (spot : Nat) : Bool := spot == 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  if p = «levi-b-sisi» then decide ((words.drop 11).take 1 = ["דלוי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 4 = ["ויעמידנו", "כנגד", "ראש", "תור"]) ∧
    (proposed 0 = true ∧ proposed 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 12).take 3 = ["מעמידו", "כנגד", "היוצא"]) ∧
    (ruled 1 = true ∧ ruled 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoardOppositeTheProjectingWall
