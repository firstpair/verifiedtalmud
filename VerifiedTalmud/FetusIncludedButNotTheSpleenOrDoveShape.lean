import VerifiedTalmud.Catalog
/-! 69a:22–24. The first flag says the severed piece belongs to a fetus, the second that the fetus is shaped like a dove. “And every animal” includes the fetus; “it”, whole and not lacking, excludes pieces of the spleen and kidneys, whatever the shape question. Rabbi Yoḥanan forbids a dove-shaped fetus found in a slaughtered animal; an ordinary fetus is permitted by the mother’s slaughter. -/
namespace Talmud.FetusIncludedButNotTheSpleenOrDoveShape
open Catalog

def paragraph22 : List String := ["אלא", "אמר", "קרא", "(דברים", "יד,", "ו)", "וכל", "בהמה", "לרבות", "את", "הולד"]
def paragraph23 : List String := ["אי", "הכי", "אפילו", "חותך", "מן", "הטחול", "ומן", "הכליות", "נמי", "אלמה", "תנן", "חותך", "מן", "העובר", "שבמעיה", "מותר", "באכילה", "מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה", "אמר", "קרא", "אותה", "שלמה", "ולא", "חסרה"]
def paragraph24 : List String := ["אלא", "מעתה", "השוחט", "את", "הבהמה", "ומצא", "בה", "דמות", "יונה", "תשתרי", "אלמה", "אמר", "רבי", "יוחנן", "השוחט", "את", "הבהמה", "ומצא", "בה", "דמות", "יונה", "אסור", "באכילה"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev permittedBySlaughter (fetus doveShaped : Bool) : Bool := fetus && !doveShaped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 4 = ["אלמה", "אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 6 = ["מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה"]) ∧
    (permittedBySlaughter false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 6 = ["ומצא", "בה", "דמות", "יונה", "אסור", "באכילה"]) ∧
    (permittedBySlaughter true true = false ∧ permittedBySlaughter true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusIncludedButNotTheSpleenOrDoveShape
