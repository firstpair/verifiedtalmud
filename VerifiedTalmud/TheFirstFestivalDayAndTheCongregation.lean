import VerifiedTalmud.Catalog
/-! 13b:4–5. With all subsequent days in the new season the first Festival day must still be included. Ravina is left unnumbered. Among elders the qualifying term selects leaders of the congregation and excludes mere seniority. -/
namespace Talmud.TheFirstFestivalDayAndTheCongregation
open Catalog

def paragraph4 : List String := ["רבינא", "אמר", "לעולם", "אחרים", "בתשרי", "קיימי", "וקסברי", "אחרים", "כוליה", "חג", "בעינן", "ויו\"ט", "ראשון", "יום", "טוב", "ראשון", "חג", "האסיף", "כתיב", "חג", "הבא", "בזמן", "אסיפה:"]
def paragraph5 : List String := ["סמיכת", "זקנים:", "ת\"ר", "(ויקרא", "ד,", "טו)", "וסמכו", "זקני", "יכול", "זקני", "השוק", "ת\"ל", "עדה"]

def words : List String := paragraph4 ++ paragraph5
abbrev season455 (first rest : Bool) := first && rest
abbrev elders455 (elder leader : Bool) := elder && leader

theorem textualCase (f : Bool) :
    ((words.drop 0).take 6 = ["רבינא", "אמר", "לעולם", "אחרים", "בתשרי", "קיימי"] ∧
     (words.drop 8).take 5 = ["כוליה", "חג", "בעינן", "ויו\"ט", "ראשון"]) ∧
    (season455 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    ((words.drop 29).take 7 = ["וסמכו", "זקני", "יכול", "זקני", "השוק", "ת\"ל", "עדה"]) ∧
    (elders455 true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheFirstFestivalDayAndTheCongregation
