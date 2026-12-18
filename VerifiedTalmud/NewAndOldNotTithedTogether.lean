import VerifiedTalmud.Catalog
/-! 53b:13–14. The flag says whether the animals are diverse kinds; new and old are not, so the inference would let them be tithed together. The flag says whether both come from the same year. The comparison to grain tithe overrides the inference. -/
namespace Talmud.NewAndOldNotTithedTogether
open Catalog

def paragraph13 : List String := ["ונוהג", "בבקר", "ובצאן", "ואין", "מתעשרין", "מזה", "על", "זה", "בכבשים", "ובעזים", "וכו':", "ויהיו", "חדש", "וישן", "מתעשרין", "מזה", "על", "זה", "מק\"ו", "ומה", "כבשים", "ועזים", "שהם", "כלאים", "זה", "בזה", "מתעשרין", "מזה", "על", "זה", "חדש", "וישן", "שאינן", "כלאים", "זה", "בזה", "אינו", "דין", "שיתעשרו", "מזה", "על", "זה"]
def paragraph14 : List String := ["תלמוד", "לומר", "(דברים", "יד,", "כב)", "עשר", "תעשר", "בשתי", "מעשרות", "הכתוב", "מדבר", "אחד", "מעשר", "בהמה", "ואחד", "מעשר", "דגן", "ומקיש", "מעשר", "בהמה", "למעשר", "דגן", "מה", "מעשר", "דגן", "מחדש", "על", "הישן", "לא", "אף", "מעשר", "בהמה", "מחדש", "על", "הישן", "לא"]

def words : List String := paragraph13 ++ paragraph14
abbrev inferred2239 (_diverse : Bool) : Bool := true
abbrev byVerse2239 (sameYear : Bool) := sameYear

theorem textualCase  :
    ((words.drop 19).take 11 = ["ומה", "כבשים", "ועזים", "שהם", "כלאים", "זה", "בזה", "מתעשרין", "מזה", "על", "זה"]) ∧
    (inferred2239 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 64).take 14 = ["מה", "מעשר", "דגן", "מחדש", "על", "הישן", "לא", "אף", "מעשר", "בהמה", "מחדש", "על", "הישן", "לא"]) ∧
    (byVerse2239 false = false ∧ byVerse2239 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewAndOldNotTithedTogether
