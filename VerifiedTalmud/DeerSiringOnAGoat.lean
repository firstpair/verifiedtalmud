import VerifiedTalmud.Catalog
/-! 79b:12–13. The Rabbis are unsure whether the father’s species counts, so covering is not required. The first flag is a deer father; the second that the father’s species counts. Since the Rabbis are unsure, for Rabbi Eliezer it is certain that the father counts, so the offspring of a deer is covered. Rabbi Eliezer is taken to be Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.DeerSiringOnAGoat
open Catalog

def paragraph12 : List String := ["לעולם", "בצבי", "הבא", "על", "התיישה", "ורבנן", "ספוקי", "מספקא", "להו", "אי", "חוששין", "לזרע", "האב", "אי", "אין", "חוששין"]
def paragraph13 : List String := ["ומדלרבנן", "מספקא", "להו", "לרבי", "אליעזר", "פשיטא", "ליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mustCover (fatherDeer fatherCounts : Bool) := fatherDeer && fatherCounts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 4 = ["לרבי", "אליעזר", "פשיטא", "ליה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 8 = ["ורבנן", "ספוקי", "מספקא", "להו", "אי", "חוששין", "לזרע", "האב"]) ∧
    (mustCover true false = false ∧ mustCover false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 3 = ["ומדלרבנן", "מספקא", "להו"]) ∧
    (mustCover true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DeerSiringOnAGoat
