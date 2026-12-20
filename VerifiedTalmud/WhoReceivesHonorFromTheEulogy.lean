import VerifiedTalmud.Catalog
/-! 46b:23, 46b:24. Model the answer by distinguishing an honor to living people from their willingness to receive it through this person. Even if honor is available, a rejected source prevents acceptance. Jeremiah’s promise to the king can be valued through Israel’s honor as at his ancestors’ funerals. Test whether indirect benefit alone can explain the promise, without deciding the dilemma. -/
namespace Talmud.WhoReceivesHonorFromTheEulogy
open Catalog

def paragraph23 : List String := ["ת\"ש", "לא", "יספדו", "ולא", "יקברו", "לא", "ניחא", "לצדיקיא", "דמייקרי", "ברשיעייא"]
def paragraph24 : List String := ["תא", "שמע", "(ירמיהו", "לד,", "ה)", "בשלום", "תמות", "ובמשרפות", "אבותיך", "המלכים", "הראשונים", "אשר", "היו", "לפניך", "כן", "ישרפו", "לך", "והוי", "אדון", "יספדו", "לך", "ואי", "אמרת", "משום", "יקרא", "דחיי", "הוא", "מאי", "נפקא", "ליה", "מיניה", "הכי", "קאמר", "ליה", "לייקרו", "ביך", "ישראל", "כי", "היכי", "דמתייקרי", "באבהתך"]
def context46bp20 : List String := ["איבעיא", "להו", "הספידא", "יקרא", "דחיי", "הוי", "או", "יקרא", "דשכבי", "הוי", "למאי", "נפקא", "מינה", "דאמר", "לא", "תספדוה", "לההוא", "גברא", "אי", "נמי", "לאפוקי", "מיורשין"]
def context46bp22 : List String := ["ת\"ש", "וספדו", "לו", "כל", "ישראל", "וקברו", "אותו", "ואי", "אמרת", "משום", "יקרא", "דחיי", "הוא", "הנך", "בני", "יקרא", "נינהו", "ניחא", "להו", "לצדיקיא", "דמייקרי", "בהו", "אינשי"]
def context46bp14 : List String := ["(ירמיהו", "טז,", "ד)", "לא", "יספדו", "ולא", "יקברו", "לדומן", "על", "פני", "האדמה", "יהיו", "דלישתנו", "ממנהגא"]
def words : List String := paragraph23 ++ paragraph24

def desired (sourceFit communityHonored : Bool) := sourceFit && communityHonored
def welcome (direct others : Bool) := direct || others

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 12).take 3 = ["(ירמיהו", "לד,", "ה)"]) else
  false

theorem wrongSource (f h : Bool) :
    ((context46bp20.drop 2).take 8 = ["הספידא", "יקרא", "דחיי", "הוי", "או", "יקרא", "דשכבי", "הוי"] ∧
     (context46bp22.drop 17).take 6 = ["ניחא", "להו", "לצדיקיא", "דמייקרי", "בהו", "אינשי"] ∧
     (context46bp14.drop 3).take 4 = ["לא", "יספדו", "ולא", "יקברו"] ∧
     (words.drop 5).take 5 = ["לא", "ניחא", "לצדיקיא", "דמייקרי", "ברשיעייא"]) ∧
    (desired f h ≠ h ↔ f = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem royalPromise (d h : Bool) :
    (inPassage «jeremiah» = true ∧
     (context46bp20.drop 2).take 8 = ["הספידא", "יקרא", "דחיי", "הוי", "או", "יקרא", "דשכבי", "הוי"] ∧
     (words.drop 27).take 4 = ["והוי", "אדון", "יספדו", "לך"] ∧
     (words.drop 44).take 7 = ["לייקרו", "ביך", "ישראל", "כי", "היכי", "דמתייקרי", "באבהתך"]) ∧
    (welcome d h ≠ d ↔ d = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.WhoReceivesHonorFromTheEulogy
