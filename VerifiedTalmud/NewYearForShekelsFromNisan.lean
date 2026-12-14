import VerifiedTalmud.Catalog
/-! 7a:17–18. The flags mark the start of the year in Nisan and an offering falling due. “Renew and bring an offering from the new collection” ties the new fund to the year that begins with Nisan. The flags mark that each verse speaks of a year together with months. An analogy is drawn only between two such years; the Tishrei verse has no months, so it is not used. -/
namespace Talmud.NewYearForShekelsFromNisan
open Catalog

def paragraph17 : List String := ["ולתרומת", "שקלים:", "מנלן", "א\"ר", "יאשיה", "אמר", "קרא", "(במדבר", "כח,", "יד)", "זאת", "עולת", "חדש", "בחדשו", "לחדשי", "השנה", "אמרה", "תורה", "חדש", "והבא", "קרבן", "מתרומה", "חדשה", "וגמרי", "שנה", "שנה", "מניסן", "דכתיב", "(שמות", "יב,", "ב)", "ראשון", "הוא", "לכם", "לחדשי", "השנה"]
def paragraph18 : List String := ["ולגמור", "שנה", "שנה", "מתשרי", "דכתיב", "(דברים", "יא,", "יב)", "מראשית", "השנה", "דנין", "שנה", "שיש", "עמה", "חדשים", "משנה", "שיש", "עמה", "חדשים", "ואין", "דנין", "שנה", "שיש", "עמה", "חדשים", "משנה", "שאין", "עמה", "חדשים"]

def words : List String := paragraph17 ++ paragraph18
abbrev newFund (nisanBegins offeringDue : Bool) : Bool := nisanBegins && offeringDue
abbrev validAnalogy (aHasMonths bHasMonths : Bool) : Bool := aHasMonths && bHasMonths

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 4).take 3 = ["יאשיה", "אמר", "קרא"]) else
  false

theorem textualCase (n o : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 18).take 5 = ["חדש", "והבא", "קרבן", "מתרומה", "חדשה"]) ∧
    (newFund n o = true ↔ n = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 46).take 9 = ["דנין", "שנה", "שיש", "עמה", "חדשים", "משנה", "שיש", "עמה", "חדשים"]) ∧
    (validAnalogy a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NewYearForShekelsFromNisan
