import VerifiedTalmud.Catalog
import VerifiedTalmud.SinaiPresence
/-! 145b:16. The aligned edition continues Rabbi Yohanan’s account. In this narrative the answer on 146a:1 distinguishes representation from physical presence. Model only the argument about attendance. The sentence breaks at the page boundary. The later reply about converts provides a counterexample to a physical-only reading of attendance. -/
namespace Talmud.TheQuestionBeforeTheSinaiReply
open Catalog

def words : List String := ["מפני", "מה", "עובדי", "כוכבים", "מזוהמין", "שלא", "עמדו", "על", "הר", "סיני", "שבשעה"]

abbrev included1732 (present represented : Bool) := present || represented
def inPassage (p : Person) : Bool := [«rabbi-yochanan-b-napacha»].contains p

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["שלא", "עמדו", "על", "הר", "סיני"]) ∧
    (included1732 false r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["שלא", "עמדו", "על", "הר", "סיני", "שבשעה"]) ∧
    (included1732 false true = true ∧ ¬ Talmud.SinaiPresence.strict False True) := by
  refine ⟨by decide, ?_⟩
  simp [included1732,Talmud.SinaiPresence.strict]

end Talmud.TheQuestionBeforeTheSinaiReply
