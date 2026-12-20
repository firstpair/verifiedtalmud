import VerifiedTalmud.Catalog
/-! 7b:1, 7b:2–3, 7b:8. Model the special application to thumb and toe as taking the case outside the class for the proposed argument. Explicit comparison restores the altar requirements for blood and portions. Remove the impediment due to the deceased brother. The proposed broader inference adds a case exactly where the independent impediment as wife’s sister remains. Take the first permission in Ulla’s purification case as preceding a second obstacle. Test the proposed parallel when the deceased brother’s marriage precedes the survivor’s and when their order is reversed. Exclude simultaneity. -/
namespace Talmud.RestoringARequirementAndExtendingALicense
open Catalog

def paragraph1 : List String := ["תלמוד", "לומר", "(ויקרא", "יד,", "יג)", "כי", "כחטאת", "האשם", "הוא", "מה", "חטאת", "טעונה", "מתן", "דמים", "ואימורים", "לגבי", "מזבח", "אף", "אשם", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]
def paragraph2 : List String := ["ואי", "לא", "אהדריה", "קרא", "ה\"א", "למאי", "דנפק", "נפק", "ולמאי", "דלא", "נפק", "לא", "נפק", "ה\"נ", "ה\"א", "אשת", "אח", "דאישתרא", "אישתראי", "שאר", "עריות", "לא"]
def paragraph3 : List String := ["אלא", "סד\"א", "תיתי", "במה", "מצינו", "מאשת", "אח", "מה", "אשת", "אח", "מייבמה", "אף", "אחות", "אשה", "תתייבם"]
def paragraph8 : List String := ["ואמר", "עולא", "מה", "טעם", "הואיל", "והותר", "לצרעתו", "הותר", "לקרויו", "מי", "דמי", "לדעולא"]
def context7ap15 : List String := ["לפי", "שיצא", "אשם", "מצורע", "לידון", "בדבר", "החדש", "בבהן", "יד", "ובהן", "רגל", "הימנית", "יכול", "לא", "יהא", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]
def context7bp4 : List String := ["מי", "דמי", "התם", "חד", "איסורא", "הכא", "תרי", "איסורי", "מהו", "דתימא", "הואיל", "ואישתרי", "אישתרי"]
def context7bp5 : List String := ["ומנא", "תימרא", "דאמרינן", "הואיל", "ואישתרי", "אישתרי", "דתניא", "מצורע", "שחל", "שמיני", "שלו", "בערב", "הפסח", "וראה", "קרי", "בו", "ביום", "וטבל", "אמרו", "חכמים", "אע\"פ", "שאין", "טבול", "יום", "אחר", "נכנס", "זה", "נכנס"]
def context8ap1 : List String := ["תינח", "היכא", "דנשא", "מת", "ואחר", "כך", "נשא", "חי", "דמגו", "דאישתרי", "איסור", "אשת", "אח", "אישתרי", "נמי", "איסור", "אחות", "אשה"]
def context8ap2 : List String := ["אלא", "נשא", "חי", "ואח\"כ", "נשא", "מת", "איסור", "אחות", "אשה", "קדים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph8

def retained (singledOut restored : Bool) := !singledOut || restored
def sequential (first second : Nat) := decide (first < second)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 62).take 2 = ["ואמר", "עולא"]) else
  false

theorem guiltOffering (out : Bool) :
    ((context7ap15.drop 7).take 5 = ["בבהן", "יד", "ובהן", "רגל", "הימנית"] ∧
     (words.drop 17).take 8 = ["אף", "אשם", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]) ∧
    (retained out true ≠ retained out false ↔ out = true) := by
  refine ⟨by decide, ?_⟩
  cases out <;> decide

theorem additionalProhibition (sister : Bool) :
    ((context7bp4.drop 2).take 6 = ["התם", "חד", "איסורא", "הכא", "תרי", "איסורי"] ∧
     (words.drop 40).take 7 = ["אשת", "אח", "דאישתרא", "אישתראי", "שאר", "עריות", "לא"] ∧
     (words.drop 58).take 4 = ["אף", "אחות", "אשה", "תתייבם"]) ∧
    ((!sister) ≠ true ↔ sister = true) := by
  refine ⟨by decide, ?_⟩
  cases sister <;> decide

theorem orderOfMarriages (dead live : Nat) :
    (inPassage «ulla» = true ∧
     (context7bp5.drop 7).take 6 = ["מצורע", "שחל", "שמיני", "שלו", "בערב", "הפסח"] ∧
     (context8ap1.drop 2).take 6 = ["דנשא", "מת", "ואחר", "כך", "נשא", "חי"] ∧
     (context8ap2.drop 6).take 4 = ["איסור", "אחות", "אשה", "קדים"] ∧
     (words.drop 66).take 5 = ["הואיל", "והותר", "לצרעתו", "הותר", "לקרויו"]) ∧
    (dead ≠ live → (sequential dead live = false ↔ sequential live dead = true)) := by
  refine ⟨by decide, ?_⟩
  simp [sequential] <;> omega

end Talmud.RestoringARequirementAndExtendingALicense
