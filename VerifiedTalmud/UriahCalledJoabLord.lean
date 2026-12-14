import VerifiedTalmud.Catalog
/-! 56a:10–11. A true flag marks the slain man as a rebel against the king. Record the form of address the Gemara cites as the ground for treating him as a rebel. -/
namespace Talmud.UriahCalledJoabLord
open Catalog

def paragraph10 : List String := ["(שמואל", "ב", "יב,", "ט)", "ואותו", "הרגת", "בחרב", "בני", "עמון", "מה", "חרב", "בני", "עמון", "אי", "אתה", "נענש", "עליו", "אף", "אוריה", "החתי", "אי", "אתה", "נענש", "עליו"]
def paragraph11 : List String := ["מאי", "טעמא", "מורד", "במלכות", "הוה", "דאמר", "ליה", "(שמואל", "ב", "יא,", "יא)", "ואדוני", "יואב", "ועבדי", "אדוני", "על", "פני", "השדה", "חונים"]

def words : List String := paragraph10 ++ paragraph11
abbrev punished (rebel : Bool) := !rebel
abbrev calledLord (p : Person) : Option Person := if p = «uriah-the-hittite» then some «yoav» else none

def inPassage (p : Person) : Bool :=
  if p = «uriah-the-hittite» then decide ((words.drop 18).take 2 = ["אוריה", "החתי"]) else
  if p = «yoav» then decide ((words.drop 36).take 1 = ["יואב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «uriah-the-hittite» = true ∧
     inPassage «yoav» = true ∧
     (words.drop 13).take 4 = ["אי", "אתה", "נענש", "עליו"]) ∧
    (punished r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «uriah-the-hittite» = true ∧
     inPassage «yoav» = true ∧
     (words.drop 35).take 2 = ["ואדוני", "יואב"]) ∧
    (calledLord «uriah-the-hittite» = some «yoav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UriahCalledJoabLord
