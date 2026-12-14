import VerifiedTalmud.Catalog
/-! 9a:14–15. The first tanna allows one for two and two for one, even one for a hundred; Rabbi Shimon allows only one for one. ר"ש in this mishna is taken as Rabbi Shimon bar Yoḥai. Not an animal for animals: only one for one is valid in his view. -/
namespace Talmud.OneForOneSubstitution
open Catalog

def paragraph14 : List String := ["מתני׳", "ממירין", "אחד", "בשנים", "ושנים", "באחד", "אחד", "במאה", "ומאה", "באחד", "ר\"ש", "אומר", "אין", "ממירין", "אלא", "אחד", "באחד", "שנאמר", "(ויקרא", "כז,", "י)", "והיה", "הוא", "ותמורתו", "יהיה", "קדש", "מה", "הוא", "מיוחד", "אף", "היא", "מיוחדת"]
def paragraph15 : List String := ["גמ׳", "מנא", "ה\"מ", "דת\"ר", "בהמה", "בבהמה", "מכאן", "שממירין", "אחד", "בב'", "וב'", "באחד", "אחד", "במאה", "ומאה", "באחד", "ר\"ש", "אומר", "אין", "ממירין", "אלא", "אחד", "באחד", "שנאמר", "בהמה", "בבהמה", "ולא", "בהמה", "בבהמות", "ולא", "בהמות", "בבהמה"]

def words : List String := paragraph14 ++ paragraph15
abbrev substitutes (shimonView : Bool) (holy plain : Nat) : Bool := !shimonView || (holy == 1 && plain == 1)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 5 = ["ממירין", "אחד", "בשנים", "ושנים", "באחד"]) ∧
    (substitutes false 1 2 = true ∧ substitutes true 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 58).take 3 = ["ולא", "בהמה", "בבהמות"]) ∧
    (substitutes true 1 1 = true ∧ substitutes true 100 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneForOneSubstitution
