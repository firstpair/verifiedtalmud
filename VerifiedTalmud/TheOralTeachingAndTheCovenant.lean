import VerifiedTalmud.Catalog
/-! 60b:6. Read only for the sake of as a necessary condition on the stated rationale. Locate the word for mouth in the explanation and its construct form in the Exodus quotation. -/
namespace Talmud.TheOralTeachingAndTheCovenant
open Catalog

def words : List String := ["א\"ר", "יוחנן", "לא", "כרת", "הקב\"ה", "ברית", "עם", "ישראל", "אלא", "בשביל", "דברים", "שבעל", "פה", "שנאמר", "(שמות", "לד,", "כז)", "כי", "על", "פי", "הדברים", "האלה", "כרתי", "אתך", "ברית", "ואת", "ישראל:"]

abbrev claim57 (covenant oral : Bool) := covenant = true → oral = true
abbrev textOrder57 := (words.idxOf "פה",words.idxOf "פי")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 11 = ["לא", "כרת", "הקב\"ה", "ברית", "עם", "ישראל", "אלא", "בשביל", "דברים", "שבעל", "פה"]) ∧
    (¬ claim57 c o ↔ c = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 10 = ["כי", "על", "פי", "הדברים", "האלה", "כרתי", "אתך", "ברית", "ואת", "ישראל:"]) ∧
    (textOrder57.1 < textOrder57.2 ∧ textOrder57.2 < words.idxOf "כרתי" ∧ words.idxOf "כרתי" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOralTeachingAndTheCovenant
