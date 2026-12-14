import VerifiedTalmud.Catalog
/-! 48b:6–7. The Hebrew abbreviates his name, but with the patronymic it can only be the tanna Rabbi Shimon ben Elazar. Code the right side as 1 and the left as 2. The first flag marks daughters of the wealthy; the second selects his view. View 0 is the baraita, view 1 is Rabbi Ḥanina. The flag marks the single woman in his neighbourhood whom he names as the exception. -/
namespace Talmud.RightSideOrLeftSideFirst
open Catalog

def paragraph6 : List String := ["ר\"ש", "בן", "אלעזר", "אומר", "בנות", "עשירים", "צד", "ימין", "ממהר", "לבא", "שנישוף", "באפקריסותן", "בנות", "עניים", "צד", "שמאל", "ממהר", "לבא", "מפני", "ששואבות", "כדי", "מים", "עליהן", "ואיבעית", "אימא", "מפני", "שנושאין", "אחיהן", "על", "גססיהן"]
def paragraph7 : List String := ["ת\"ר", "צד", "שמאל", "קודם", "לצד", "ימין", "רבי", "חנינא", "בן", "אחי", "ר'", "יהושע", "אומר", "מעולם", "לא", "קדם", "צד", "שמאל", "לצד", "ימין", "חוץ", "מאחת", "שהיתה", "בשכונתי", "שקדם", "צד", "שמאל", "לצד", "ימין", "וחזר", "לאיתנו"]

def words : List String := paragraph6 ++ paragraph7
abbrev firstSide (wealthy shimonView : Bool) : Nat := if shimonView then (if wealthy then 1 else 2) else 2
abbrev leftFirst (view : Nat) (neighbour : Bool) : Bool := if view = 0 then true else neighbour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 2 = ["בן", "אלעזר"]) else
  if p = «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» then decide ((words.drop 37).take 3 = ["חנינא", "בן", "אחי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» = true ∧
     (words.drop 4).take 6 = ["בנות", "עשירים", "צד", "ימין", "ממהר", "לבא"] ∧
     (words.drop 12).take 6 = ["בנות", "עניים", "צד", "שמאל", "ממהר", "לבא"]) ∧
    (firstSide true true = 1 ∧ firstSide false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» = true ∧
     (words.drop 31).take 5 = ["צד", "שמאל", "קודם", "לצד", "ימין"] ∧
     (words.drop 43).take 11 = ["מעולם", "לא", "קדם", "צד", "שמאל", "לצד", "ימין", "חוץ", "מאחת", "שהיתה", "בשכונתי"]) ∧
    (leftFirst 1 n = n ∧ leftFirst 0 n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RightSideOrLeftSideFirst
