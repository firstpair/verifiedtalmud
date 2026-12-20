import VerifiedTalmud.Catalog
/-! 99b:13, 99b:14. Use the ten categories in order, stripping conjunctions and definite articles. Remove the two expressly excluded from home delivery. The count concerns descriptions, not distinct individuals. Group the first three descriptions by the stated capacity rationale, the next two by the answer on the next side and the sixth by concern about lineage inference. All six remain on the home list. -/
namespace Talmud.TenCategoriesAtTheThreshingFloor
open Catalog

def paragraph13 : List String := ["ת\"ר", "עשרה", "אין", "חולקין", "להם", "תרומה", "בבית", "הגרנות", "ואלו", "הן", "חרש", "שוטה", "וקטן", "טומטום", "ואנדרוגינוס", "והעבד", "והאשה", "והערל", "והטמא", "ונושא", "אשה", "שאינה", "הוגנת", "לו", "וכולן", "משגרין", "להם", "לבתיהם", "חוץ", "מטמא", "ונושא", "אשה", "שאינה", "הוגנת", "לו"]
def paragraph14 : List String := ["בשלמא", "חרש", "שוטה", "וקטן", "לאו", "בני", "דיעה", "נינהו", "טומטום", "ואנדרוגינוס", "נמי"]
def context100ap1 : List String := ["בריה", "בפני", "עצמה", "נינהו", "עבד", "נמי", "דלמא", "אתי", "לאסוקי", "מתרומה", "ליוחסין", "ערל", "וטמא", "משום", "דמאיסי", "נושא", "אשה", "שאינה", "הוגנת", "לו", "משום", "קנסא", "אלא", "אשה", "מאי", "טעמא", "לא"]
def words : List String := paragraph13 ++ paragraph14

def categories := ["חרש","שוטה","קטן","טומטום","אנדרוגינוס","עבד","אשה","ערל","טמא","נושא אשה שאינה הוגנת לו"]
def sentHome := categories.filter (fun x => x != "טמא" && x != "נושא אשה שאינה הוגנת לו")

theorem twoExceptions :
    ((words.drop 1).take 7 = ["עשרה", "אין", "חולקין", "להם", "תרומה", "בבית", "הגרנות"] ∧
     (words.drop 28).take 7 = ["חוץ", "מטמא", "ונושא", "אשה", "שאינה", "הוגנת", "לו"]) ∧
    (categories.Nodup ∧ categories.length = 10 ∧ sentHome.length = 8 ∧ sentHome = categories.take 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem differentGrounds :
    ((context100ap1.drop 0).take 4 = ["בריה", "בפני", "עצמה", "נינהו"] ∧
     (context100ap1.drop 4).take 7 = ["עבד", "נמי", "דלמא", "אתי", "לאסוקי", "מתרומה", "ליוחסין"] ∧
     (words.drop 36).take 7 = ["חרש", "שוטה", "וקטן", "לאו", "בני", "דיעה", "נינהו"] ∧
     (words.drop 43).take 3 = ["טומטום", "ואנדרוגינוס", "נמי"]) ∧
    ((categories.take 3 ++ ((categories.drop 3).take 2) ++ ["עבד"]) = sentHome.take 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenCategoriesAtTheThreshingFloor
