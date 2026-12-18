import VerifiedTalmud.Catalog
/-! 26b:2–3. Rabbi Yohanan responds to Rabbi Abbahu at 26a:17. Compare the added class with an existing obligation. Restrict the comparison to the two motives in the continuation. The explanation assigns deliberate provocation to a different category. Compare the narrower term with the proposal to include both motives, assuming exactly one. -/
namespace Talmud.TheLostItemAndTheScopeOfTheTerm
open Catalog

def paragraph2 : List String := ["א\"ל", "אני", "שונה", "(דברים", "כב,", "ג)", "לכל", "אבידת", "אחיך", "לרבות", "את", "המומר", "ואת", "אמרת", "היו", "מורידין", "סמי", "מכאן", "מומר"]
def paragraph3 : List String := ["ולישני", "ליה", "כאן", "במומר", "אוכל", "נבילות", "לתיאבון", "כאן", "במומר", "אוכל", "נבילות", "להכעיס", "קסבר", "אוכל", "נבילות", "להכעיס", "מין", "הוא"]

def words : List String := paragraph2 ++ paragraph3
def context26ap17 : List String := ["תני", "רבי", "אבהו", "קמיה", "דר'", "יוחנן", "העובדי", "כוכבים", "ורועי", "בהמה", "דקה", "לא", "מעלין"]
abbrev included1985 (appetite defiance : Bool) := appetite && !defiance
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context26ap17.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context26ap17.drop 4).take 2 = ["דר'", "יוחנן"]) else
  false

theorem textualCase (p a d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["לכל", "אבידת", "אחיך", "לרבות", "את", "המומר"]) ∧
    ((p || included1985 a d) ≠ p ↔ p = false ∧ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 16 = ["כאן", "במומר", "אוכל", "נבילות", "לתיאבון", "כאן", "במומר", "אוכל", "נבילות", "להכעיס", "קסבר", "אוכל", "נבילות", "להכעיס", "מין", "הוא"]) ∧
    (included1985 a (!a) ≠ (a || !a) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheLostItemAndTheScopeOfTheTerm
