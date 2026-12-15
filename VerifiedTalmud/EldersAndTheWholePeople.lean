import VerifiedTalmud.Catalog
/-! 102b:11–13. Allow Rav Yosef’s objection to relying on elders alone. The added wording matters if a righteous remnant exists. Accept the passage’s inference from the seven thousand and the participation of the whole people. This tests the response to the objection alone. -/
namespace Talmud.EldersAndTheWholePeople
open Catalog

def paragraph11 : List String := ["מאי", "מחמד", "עיניך", "לאו", "ס\"ת"]
def paragraph12 : List String := ["דילמא", "עבודת", "כוכבים", "לא", "ס\"ד", "דכתיב", "(מלכים", "א", "כ,", "ח)", "ויאמרו", "אליו", "כל", "הזקנים", "וכל", "העם", "(לא", "תאבה", "ולא", "תשמע)", "ודילמא", "סבי", "דבהתא", "הוו", "מי", "לא", "כתיב", "(שמואל", "ב", "יז,", "ד)", "ויישר", "הדבר", "בעיני", "אבשלום", "(והזקנים)", "[ובעיני", "כל", "זקני", "ישראל]", "ואמר", "רב", "יוסף", "סבי", "דבהתא"]
def paragraph13 : List String := ["התם", "לא", "כתיב", "וכל", "העם", "הכא", "כתיב", "וכל", "העם", "דאי", "אפשר", "דלא", "הוו", "בהון", "צדיקי", "וכתיב", "(מלכים", "א", "יט,", "יח)", "והשארתי", "בישראל", "שבעת", "אלפים", "כל", "הברכים", "אשר", "לא", "כרעו", "לבעל", "וכל", "הפה", "אשר", "לא", "נשק", "לו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev includesRighteous (eldersReliable allPeople remnant : Bool) := eldersReliable || (allPeople && remnant)

def inPassage (p : Person) : Bool :=
  if p = «absalom» then decide ((words.drop 39).take 1 = ["אבשלום"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 46).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «absalom» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 4 = ["ויישר", "הדבר", "בעיני", "אבשלום"] ∧
     (words.drop 45).take 5 = ["ואמר", "רב", "יוסף", "סבי", "דבהתא"] ∧
     (words.drop 50).take 9 = ["התם", "לא", "כתיב", "וכל", "העם", "הכא", "כתיב", "וכל", "העם"]) ∧
    (includesRighteous false true r ≠ includesRighteous false false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «absalom» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 59).take 6 = ["דאי", "אפשר", "דלא", "הוו", "בהון", "צדיקי"] ∧
     (words.drop 70).take 4 = ["והשארתי", "בישראל", "שבעת", "אלפים"]) ∧
    (includesRighteous e true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EldersAndTheWholePeople
