import VerifiedTalmud.Catalog
/-! 37b:13–15. Fix the sin offering as teaching combination. Only a different reading of the soaked substance supplies a separate rule of flavor. Rabbi Akiva assigns combination to both verses. The Rabbis distinguish their lessons. -/
namespace Talmud.TwoVersesAndTheSoakedGrapes
open Catalog

def paragraph13 : List String := ["ורבנן", "אמרי", "לך", "חטאת", "להיתר", "מצטרף", "לאיסור", "וחולין", "מקדשים", "לא", "גמרינן"]
def paragraph14 : List String := ["ומשרת", "ליתן", "טעם", "כעיקר", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה"]
def paragraph15 : List String := ["ור'", "עקיבא", "תרוייהו", "להיתר", "מצטרף", "לאיסור", "והוו", "להו", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאים", "כאחד", "אין", "מלמדין"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
inductive Rule where | combine | flavor deriving DecidableEq
abbrev soaked (akiva : Bool) : Rule := if akiva then .combine else .flavor
abbrev duplicated (a : Bool) := soaked a = .combine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 21).take 2 = ["ור'", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["חטאת", "להיתר", "מצטרף", "לאיסור"] ∧
     (words.drop 11).take 10 = ["ומשרת", "ליתן", "טעם", "כעיקר", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה"]) ∧
    (soaked a = .flavor ↔ ¬ duplicated a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 6 = ["ור'", "עקיבא", "תרוייהו", "להיתר", "מצטרף", "לאיסור"] ∧
     (words.drop 34).take 6 = ["שני", "כתובין", "הבאים", "כאחד", "אין", "מלמדין"]) ∧
    (duplicated true ∧ ¬ duplicated false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesAndTheSoakedGrapes
