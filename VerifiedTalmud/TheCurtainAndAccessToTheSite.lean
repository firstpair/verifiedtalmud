import VerifiedTalmud.Catalog
/-! 21b:5. Record the list of express permissions for this location, without generalizing to other places. An empty list means that the passage grants neither entry in that phase. Only the afflicted person’s earlier exclusion is explicitly quoted. -/
namespace Talmud.TheCurtainAndAccessToTheSite
open Catalog

def words : List String := ["וכן", "מצינו", "באהל", "מועד", "שבמדבר", "שכל", "זמן", "שהוא", "נטוי", "אמרה", "תורה", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "הוגללו", "הפרוכת", "הותרו", "זבין", "והמצורעים", "ליכנס", "שם"]

abbrev access67 (rolled : Bool) := if rolled then ["זבין","והמצורעים"] else []

theorem textualCase  :
    ((words.drop 5).take 4 = ["שכל", "זמן", "שהוא", "נטוי"] ∧
     (words.drop 14).take 5 = ["וישלחו", "מן", "המחנה", "כל", "צרוע"] ∧
     (words.drop 19).take 7 = ["הוגללו", "הפרוכת", "הותרו", "זבין", "והמצורעים", "ליכנס", "שם"]) ∧
    ((words.drop (words.idxOf "הותרו" + 1)).take 2 = access67 true ∧ words.idxOf "צרוע" < words.idxOf "הוגללו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 19).take 7 = ["הוגללו", "הפרוכת", "הותרו", "זבין", "והמצורעים", "ליכנס", "שם"]) ∧
    (("זבין" ∈ access67 r ↔ "והמצורעים" ∈ access67 r) ∧ ("והמצורעים" ∈ access67 r ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheCurtainAndAccessToTheSite
