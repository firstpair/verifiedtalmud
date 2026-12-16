import VerifiedTalmud.Catalog
/-! 13b:6. Count passing under the camel as the stronger instance of the halter entry. This enumerates a traditional list without making a causal claim about learning. Reading the inscription on a grave is an additional entry, separate from looking at the face of the deceased. -/
namespace Talmud.CountingTheObstaclesToStudy
open Catalog

def words : List String := ["עשרה", "דברים", "קשים", "ללימוד", "העובר", "תחת", "האפסר", "[הגמל]", "וכל", "שכן", "תחת", "גמל", "[עצמו]", "והעובר", "בין", "שני", "גמלים", "והעובר", "בין", "שתי", "נשים", "והאשה", "העוברת", "בין", "שני", "אנשים", "והעובר", "מתחת", "ריח", "רע", "של", "נבילה", "והעובר", "תחת", "הגשר", "שלא", "עברו", "תחתיו", "מים", "מ'", "יום", "והאוכל", "פת", "שלא", "בשל", "כל", "צרכו", "והאוכל", "בשר", "מזוהמא", "ליסטרון", "והשותה", "מאמת", "המים", "העוברת", "בבית", "הקברות", "והמסתכל", "בפני", "המת", "ויש", "אומרים", "אף", "הקורא", "כתב", "שעל", "גבי", "הקבר"]

abbrev obstacles627 := ["halter","two camels","two women","two men","odor","bridge","bread","utensil","channel","face"]
abbrev list627 (extra : Bool) := obstacles627 ++ (if extra then ["inscription"] else [])

theorem textualCase  :
    ((words.drop 0).take 4 = ["עשרה", "דברים", "קשים", "ללימוד"] ∧
     (words.drop 4).take 9 = ["העובר", "תחת", "האפסר", "[הגמל]", "וכל", "שכן", "תחת", "גמל", "[עצמו]"]) ∧
    ((list627 false).length = 10 ∧ (list627 false)[5]? = some "bridge") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 60).take 8 = ["ויש", "אומרים", "אף", "הקורא", "כתב", "שעל", "גבי", "הקבר"]) ∧
    ((list627 true).length = 11 ∧ (list627 true).take 10 = list627 false ∧ (list627 true).getLast? = some "inscription") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingTheObstaclesToStudy
