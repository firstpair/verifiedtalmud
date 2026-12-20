import VerifiedTalmud.Catalog
/-! 27a:5. Assume a missed visit. Determine when adding the son’s illness to the other listed obstacles changes the classification. Model the initial dispute about preserving lodged rights when a party is unable to appear. Treat the obstacle as established independently of the thirty-day deadline, leaving the later qualifications open. -/
namespace Talmud.ThreeObstaclesToAMeal
open Catalog

def words : List String := ["מתני׳", "נדרי", "אונסין", "הדירו", "חבירו", "שיאכל", "אצלו", "וחלה", "הוא", "או", "שחלה", "בנו", "או", "שעכבו", "נהר", "הרי", "אלו", "נדרי", "אונסין:"]
def context27ap6 : List String := ["גמ׳", "ההוא", "גברא", "דאתפיס", "זכוותא", "בבי", "דינא", "ואמר", "אי", "לא", "אתינא", "עד", "תלתין", "יומין", "ליבטלון", "הני", "זכוותאי", "איתניס", "ולא", "אתא", "אמר", "רב", "הונא", "בטיל", "זכוותיה"]
def context27ap7 : List String := ["אמר", "ליה", "רבא", "אנוס", "הוא", "ואנוס", "רחמנא", "פטריה", "דכתיב", "(דברים", "כב)", "ולנערה", "לא", "תעשה", "דבר"]
def context27ap8 : List String := ["וכי", "תימא", "קטלא", "שאני", "והתנן", "נדרי", "אונסין", "הדירו", "חבירו", "שיאכל", "אצלו", "וחלה", "הוא", "או", "שחלה", "בנו", "או", "שעיכבו", "נהר", "הרי", "אלו", "נדרי", "אונסין"]


def excused (ill sonIll river : Bool) := ill || sonIll || river
def retain (byDeadline excuse applyException : Bool) := byDeadline || (excuse && applyException)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context27ap6.drop 21).take 2 = ["רב", "הונא"]) else
  if p = «rava» then decide ((context27ap7.drop 0).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem independent (a r : Bool) :
    ((words.drop 7).take 8 = ["וחלה", "הוא", "או", "שחלה", "בנו", "או", "שעכבו", "נהר"]) ∧
    (excused a true r ≠ excused a false r ↔ a = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem court (d e : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (context27ap8.drop 4).take 3 = ["והתנן", "נדרי", "אונסין"] ∧
     (words.drop 15).take 4 = ["הרי", "אלו", "נדרי", "אונסין:"]) ∧
    (retain d e true ≠ retain d e false ↔ d = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.ThreeObstaclesToAMeal
