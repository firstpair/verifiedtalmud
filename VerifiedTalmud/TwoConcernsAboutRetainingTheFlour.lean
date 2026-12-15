import VerifiedTalmud.Catalog
/-! 46b:8–11. Compare refusal by the priest with the alternative that the owner wrongly considers his dough ready. Either defeats reliance on the proposed arrangement. Model only the two concerns stated here. The owner may know the rule but misunderstand its reason. -/
namespace Talmud.TwoConcernsAboutRetainingTheFlour
open Catalog

def paragraph8 : List String := ["בתרי", "מני", "צאית", "בחד", "מנא", "לא", "צאית"]
def paragraph9 : List String := ["ואיבעית", "אימא", "לעולם", "כהן", "מיצת", "ציית", "וקסבר", "בעל", "הבית", "נתקנה", "עיסתו", "ואתי", "למיכל", "בטיבלא"]
def paragraph10 : List String := ["והאמרת", "אדם", "יודע", "שאין", "מפרישין", "חלה", "קמח", "יודע", "ואינו", "יודע", "יודע", "שאין", "מפרישין", "חלה", "קמח", "ואינו", "יודע", "דסבר", "טעמא", "מאי", "משום", "טירחא", "דכהן", "טירחא", "דכהן", "קבלה", "עליה"]
def paragraph11 : List String := ["ותיהוי", "תרומה", "ויחזור", "ויתרום", "מי", "לא", "תנן", "משאינו", "נקוב", "על", "הנקוב", "תרומה", "ויחזור", "ויתרום", "הא", "אוקימנא", "בתרי", "מאני", "צאית", "בחד", "מנא", "לא", "צאית"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev risk (priestListens ownerMistaken : Bool) := !priestListens || ownerMistaken

theorem textualCase  :
    ((words.drop 0).take 7 = ["בתרי", "מני", "צאית", "בחד", "מנא", "לא", "צאית"] ∧
     (words.drop 9).take 9 = ["לעולם", "כהן", "מיצת", "ציית", "וקסבר", "בעל", "הבית", "נתקנה", "עיסתו"]) ∧
    (risk false false = true ∧ risk true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 28).take 3 = ["יודע", "ואינו", "יודע"] ∧
     (words.drop 64).take 7 = ["בתרי", "מאני", "צאית", "בחד", "מנא", "לא", "צאית"]) ∧
    (risk true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoConcernsAboutRetainingTheFlour
