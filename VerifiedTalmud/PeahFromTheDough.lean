import VerifiedTalmud.Catalog
/-! 94a:9–10. Stages: 0 standing grain, 1 sheaves, 2 the pile, 3 dough. Once the pile is smoothed he tithes first and then gives pe’a. In Rabbi Yishmael’s name pe’a may be given even from the dough, so a changed item keeps its status. -/
namespace Talmud.PeahFromTheDough
open Catalog

def paragraph9 : List String := ["ר'", "ישמעאל", "מאי", "היא", "דתניא", "מצות", "פאה", "להפריש", "מן", "הקמה", "לא", "הפריש", "מן", "הקמה", "מפריש", "מן", "העומרים", "לא", "הפריש", "מן", "העומרים", "מפריש", "מן", "הכרי", "עד", "שלא", "מרחו"]
def paragraph10 : List String := ["מרחו", "מעשר", "ונותן", "לו", "משום", "ר'", "ישמעאל", "אמרו", "אף", "מפריש", "מן", "העיסה", "ונותן", "לו"]

def words : List String := paragraph9 ++ paragraph10
abbrev peahAllowed (stage : Nat) (yishmael : Bool) : Bool := decide (stage ≤ 2) || (yishmael && stage == 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 3 = ["ישמעאל", "מאי", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 7 = ["לא", "הפריש", "מן", "העומרים", "מפריש", "מן", "הכרי"]) ∧
    (peahAllowed 0 false = true ∧ peahAllowed 2 false = true ∧ peahAllowed 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 6 = ["אף", "מפריש", "מן", "העיסה", "ונותן", "לו"]) ∧
    (peahAllowed 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeahFromTheDough
