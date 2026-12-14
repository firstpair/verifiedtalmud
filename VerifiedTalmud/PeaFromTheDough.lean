import VerifiedTalmud.Catalog
/-! 6a:9–10. Stages are numbered: standing grain 1, sheaves 2, pile before smoothing 3; pe’a may still be separated at each of them. The first flag marks Rabbi Yishmael’s view, the second that the grain was kneaded; on his view pe’a is still separated from the dough, which refutes Abaye. -/
namespace Talmud.PeaFromTheDough
open Catalog

def paragraph9 : List String := ["והרי", "פאה", "דרחמנא", "אמר", "(ויקרא", "כג,", "כב)", "לא", "תכלה", "פאת", "שדך", "בקוצרך", "ותנן", "מצות", "פאה", "להפריש", "מן", "הקמה", "לא", "הפריש", "מן", "הקמה", "יפריש", "מן", "העמרים", "לא", "הפריש", "מן", "העמרים", "יפריש", "מן", "הכרי", "עד", "שלא", "מירחו"]
def paragraph10 : List String := ["מירחו", "מעשרו", "ונותן", "לו", "משום", "רבי", "ישמעאל", "אמרו", "אף", "מפריש", "מן", "העיסה", "תיובתא", "דאביי"]

def words : List String := paragraph9 ++ paragraph10
abbrev peaStage (stage : Nat) : Bool := stage ≤ 3
abbrev fromDough (followsYishmael kneaded : Bool) := followsYishmael && kneaded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 39).take 3 = ["משום", "רבי", "ישמעאל"]) else
  if p = «abaye» then decide ((words.drop 47).take 2 = ["תיובתא", "דאביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 7 = ["לא", "הפריש", "מן", "הקמה", "יפריש", "מן", "העמרים"]) ∧
    (peaStage 1 = true ∧ peaStage 2 = true ∧ peaStage 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 4 = ["אף", "מפריש", "מן", "העיסה"]) ∧
    (fromDough true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PeaFromTheDough
