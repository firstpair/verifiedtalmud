import VerifiedTalmud.Catalog
/-! 43b:15–16. The first flag marks fashioning in order to learn, the second in order to practise. “You shall not learn to do”, but you may learn in order to understand and to teach. The first flag marks a figure on a respectable vessel, the second his view. On his view only those on respectable vessels are forbidden. He is taken as Rabban Shimon ben Gamliel (II) of the mishna. -/
namespace Talmud.LearningToUnderstandAndRespectableVessels
open Catalog

def paragraph15 : List String := ["ואיבעית", "אימא", "להתלמד", "שאני", "דתניא", "(דברים", "יח,", "ט)", "לא", "תלמד", "לעשות", "אבל", "אתה", "למד", "להבין", "ולהורות:"]
def paragraph16 : List String := ["רשב\"ג", "אומר", "וכו':", "איזו", "הן", "מכובדין", "ואיזו", "הן", "מבוזין"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayFashion (toLearn toDo : Bool) : Bool := toLearn && !toDo
abbrev figureForbidden (respectable rsgView : Bool) : Bool := respectable || !rsgView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 4 = ["אבל", "אתה", "למד", "להבין"]) ∧
    (mayFashion true false = true ∧ mayFashion l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 6 = ["איזו", "הן", "מכובדין", "ואיזו", "הן", "מבוזין"]) ∧
    (figureForbidden r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LearningToUnderstandAndRespectableVessels
