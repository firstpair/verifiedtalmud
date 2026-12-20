import VerifiedTalmud.Catalog
/-! 47b:14. Take the answer’s publicity claim as a conditional. A burial acquiring its place in this way would have been known. Lack of notice excludes that specific explanation, without proving its converse. Compare the three classes in the baraita. Public harm supplies an independent ground for removal. Keep later use of the site outside this test. -/
namespace Talmud.PublicNoticeAndTheDiscoveredGrave
open Catalog

def words : List String := ["וקבר", "הנמצא", "מותר", "לפנותו", "דילמא", "מת", "מצוה", "הוא", "ומת", "מצוה", "קנה", "מקומו", "שאני", "מת", "מצוה", "דקלא", "אית", "ליה"]
def context47bp11 : List String := ["תא", "שמע", "נמצא", "אתה", "אומר", "שלש", "קברות", "הן", "קבר", "הנמצא", "קבר", "הידוע", "קבר", "המזיק", "את", "הרבים", "קבר", "הנמצא", "מותר", "לפנותו", "פינהו", "מקומו", "טהור", "ומותר", "בהנאה"]
def context47bp12 : List String := ["קבר", "הידוע", "אסור", "לפנותו", "פינהו", "מקומו", "טמא", "ואסור", "בהנאה"]
def context47bp13 : List String := ["קבר", "המזיק", "את", "הרבים", "מותר", "לפנותו", "פינהו", "מקומו", "טהור", "ואסור", "בהנאה", "הכא", "נמי", "בקבר", "בנין"]


def removable (known harmful : Bool) := !known || harmful

theorem notice (acquired notice : Bool) :
    ((words.drop 8).take 4 = ["ומת", "מצוה", "קנה", "מקומו"] ∧
     (words.drop 12).take 6 = ["שאני", "מת", "מצוה", "דקלא", "אית", "ליה"]) ∧
    ((acquired = true → notice = true) → notice = false → acquired = false) := by
  refine ⟨by decide, ?_⟩
  cases acquired <;> cases notice <;> decide

theorem thirdCategory (k h : Bool) :
    ((context47bp11.drop 16).take 4 = ["קבר", "הנמצא", "מותר", "לפנותו"] ∧
     (context47bp12.drop 0).take 4 = ["קבר", "הידוע", "אסור", "לפנותו"] ∧
     (context47bp13.drop 0).take 6 = ["קבר", "המזיק", "את", "הרבים", "מותר", "לפנותו"] ∧
     (words.drop 0).take 4 = ["וקבר", "הנמצא", "מותר", "לפנותו"]) ∧
    ((removable k h = true ∧ k = true) ↔ k = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases h <;> decide

end Talmud.PublicNoticeAndTheDiscoveredGrave
