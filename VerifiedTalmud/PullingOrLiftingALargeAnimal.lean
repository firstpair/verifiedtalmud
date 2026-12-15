import VerifiedTalmud.Catalog
/-! 11b:4–5. Ulla reports that Rabbi Elazar (ben Pedat, assumed) holds a large animal is acquired by pulling. View 0 is that ruling and the Sages of the baraita, view 1 Rabbi Shimon; method 0 is pulling, 1 lifting. Rabbi Shimon (written ר"ש in a baraita, the project convention for shimon-bar-yochai) holds that both large and small animals are acquired by lifting. -/
namespace Talmud.PullingOrLiftingALargeAnimal
open Catalog

def paragraph4 : List String := ["ואמר", "עולא", "א\"ר", "אלעזר", "בהמה", "גסה", "נקנית", "במשיכה"]
def paragraph5 : List String := ["והא", "אנן", "תנן", "במסירה", "הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "וחכ\"א", "זו", "וזו", "במשיכה", "ר\"ש", "אומר", "זו", "וזו", "בהגבהה"]

def words : List String := paragraph4 ++ paragraph5
abbrev acquiredBy (view method : Nat) : Bool := (decide (view = 0) && decide (method = 0)) || (decide (view = 1) && decide (method = 1))

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["ואמר", "עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["בהמה", "גסה", "נקנית", "במשיכה"]) ∧
    (acquiredBy 0 0 = true ∧ acquiredBy 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 5 = ["ר\"ש", "אומר", "זו", "וזו", "בהגבהה"]) ∧
    (acquiredBy 1 1 = true ∧ acquiredBy 1 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PullingOrLiftingALargeAnimal
