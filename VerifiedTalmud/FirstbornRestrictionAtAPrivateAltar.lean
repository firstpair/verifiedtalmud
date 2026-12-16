import VerifiedTalmud.Catalog
/-! 118a:3–4. Both proposed readings require a priest there regardless of birth status. Removing the proposed firstborn condition admits exactly the additional case of a non-priest who is not firstborn, considering these conditions alone. -/
namespace Talmud.FirstbornRestrictionAtAPrivateAltar
open Catalog

def paragraph3 : List String := ["זר", "(ויקרא", "יז,", "ו)", "מוזרק", "הכהן", "את", "הדם", "על", "מזבח", "ה'", "נפקא"]
def paragraph4 : List String := ["מהו", "דתימא", "ליבעי", "קדוש", "בכורות", "כמעיקרא", "קא", "משמע", "לן"]

def words : List String := paragraph3 ++ paragraph4
abbrev eligible354 (isPublic priest first restrictBirth : Bool) := priest || (!isPublic && (!restrictBirth || first))

theorem textualCase (p f r : Bool) :
    ((words.drop 4).take 6 = ["מוזרק", "הכהן", "את", "הדם", "על", "מזבח"]) ∧
    (eligible354 true p f r = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> cases r <;> decide

theorem consequence (p f : Bool) :
    ((words.drop 14).take 7 = ["ליבעי", "קדוש", "בכורות", "כמעיקרא", "קא", "משמע", "לן"]) ∧
    (eligible354 false p f false ≠ eligible354 false p f true ↔ p = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.FirstbornRestrictionAtAPrivateAltar
