import VerifiedTalmud.Catalog
/-! 131a:6. Rabbi Eliezer says an analogy whose words are free on one side may be used to derive and is open to refutation. The flag marks his view, the number how many sides of the analogy are free. It is free on one side only; an analogy free on both sides is usable on every view, one free on neither side on none. -/
namespace Talmud.AnalogyFreeOnOneSide
open Catalog

def words : List String := ["ואכתי", "מופנה", "מצד", "אחד", "הוא", "ושמעינן", "ליה", "לר'", "אליעזר", "דאמר", "מופנה", "מצד", "אחד", "למידין", "ומשיבין", "(ויקרא", "כג,", "יז)", "תביאו", "רבויא", "הוא"]

abbrev derives (eliezerView : Bool) (freeSides : Nat) : Bool := decide (freeSides = 2) || (eliezerView && decide (freeSides = 1))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 4 = ["ושמעינן", "ליה", "לר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 5 = ["מופנה", "מצד", "אחד", "למידין", "ומשיבין"]) ∧
    (derives true 1 = true ∧ derives false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["ואכתי", "מופנה", "מצד", "אחד", "הוא"]) ∧
    (derives false 2 = true ∧ derives true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnalogyFreeOnOneSide
