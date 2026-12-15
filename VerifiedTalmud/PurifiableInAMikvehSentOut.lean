import VerifiedTalmud.Catalog
/-! 28b:12–14. The first flag marks ritual impurity, the second that the item can be purified in a ritual bath. Rabbi Yose reads “both male and female” as covering whatever has purification in a ritual bath, which excludes earthenware. The Mishnaic Rabbi Yose is taken to be Rabbi Yose ben Halafta. The first flag marks a person of definite sex, the second impurity. The Gemara keeps “male and female” for Rav’s ruling: only a definite male or female is liable for entering the Temple while impure, so a tumtum or hermaphrodite is not. -/
namespace Talmud.PurifiableInAMikvehSentOut
open Catalog

def paragraph12 : List String := ["האי", "נמי", "מבעי", "ליה", "במי", "שיש", "לו", "טהרה", "במקוה", "פרט", "לכלי", "חרס", "דברי", "רבי", "יוסי"]
def paragraph13 : List String := ["אם", "כן", "נכתוב", "רחמנא", "אדם"]
def paragraph14 : List String := ["וכי", "תימא", "אי", "כתב", "רחמנא", "אדם", "הוה", "אמינא", "כלי", "מתכות", "לא", "מכל", "טמא", "לנפש", "נפקא", "זכר", "ונקבה", "למה", "לי", "לכדרב"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mustSendOut (impure purifiableInMikveh : Bool) := impure && purifiableInMikveh
abbrev liableForEntering (definiteSex impure : Bool) := definiteSex && impure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 2 = ["רבי", "יוסי"]) else
  if p = «rav» then decide ((words.drop 39).take 1 = ["לכדרב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 11 = ["במי", "שיש", "לו", "טהרה", "במקוה", "פרט", "לכלי", "חרס", "דברי", "רבי", "יוסי"]) ∧
    (mustSendOut true false = false ∧ mustSendOut true true = true ∧ mustSendOut false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 5 = ["זכר", "ונקבה", "למה", "לי", "לכדרב"]) ∧
    (liableForEntering false i = false ∧ liableForEntering true true = true ∧ liableForEntering true false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PurifiableInAMikvehSentOut
