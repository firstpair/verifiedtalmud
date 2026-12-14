import VerifiedTalmud.Catalog
/-! 18a:9–12. The first flag marks an act of his own. He refused to open his mouth to the fire. Rabbi Yose ben Kisma, named at the start of the passage, has no catalog entry. That act was another’s, and he accepted it under oath. -/
namespace Talmud.NotByHisOwnHand
open Catalog

def paragraph9 : List String := ["אמרו", "לא", "היו", "ימים", "מועטים", "עד", "שנפטר", "רבי", "יוסי", "בן", "קיסמא", "והלכו", "כל", "גדולי", "רומי", "לקברו", "והספידוהו", "הספד", "גדול", "ובחזרתן", "מצאוהו", "לרבי", "חנינא", "בן", "תרדיון", "שהיה", "יושב", "ועוסק", "בתורה", "ומקהיל", "קהלות", "ברבים", "וס\"ת", "מונח", "לו", "בחיקו"]
def paragraph10 : List String := ["הביאוהו", "וכרכוהו", "בס\"ת", "והקיפוהו", "בחבילי", "זמורות", "והציתו", "בהן", "את", "האור", "והביאו", "ספוגין", "של", "צמר", "ושראום", "במים", "והניחום", "על", "לבו", "כדי", "שלא", "תצא", "נשמתו", "מהרה", "אמרה", "לו", "בתו", "אבא", "אראך", "בכך", "אמר", "לה", "אילמלי", "אני", "נשרפתי", "לבדי", "היה", "הדבר", "קשה", "לי", "עכשיו", "שאני", "נשרף", "וס\"ת", "עמי", "מי", "שמבקש", "עלבונה", "של", "ס\"ת", "הוא", "יבקש", "עלבוני"]
def paragraph11 : List String := ["אמרו", "לו", "תלמידיו", "רבי", "מה", "אתה", "רואה", "אמר", "להן", "גליון", "נשרפין", "ואותיות", "פורחות", "אף", "אתה", "פתח", "פיך", "ותכנס", "בך", "האש", "אמר", "להן", "מוטב", "שיטלנה", "מי", "שנתנה", "ואל", "יחבל", "הוא", "בעצמו"]
def paragraph12 : List String := ["אמר", "לו", "קלצטונירי", "רבי", "אם", "אני", "מרבה", "בשלהבת", "ונוטל", "ספוגין", "של", "צמר", "מעל", "לבך", "אתה", "מביאני", "לחיי", "העולם", "הבא", "אמר", "לו", "הן", "השבע", "לי", "נשבע", "לו", "מיד", "הרבה", "בשלהבת", "ונטל", "ספוגין", "של", "צמר", "מעל", "לבו", "יצאה", "נשמתו", "במהרה", "אף", "הוא", "קפץ", "ונפל", "לתוך", "האור"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev accepts (byOwnHand hastensDeath : Bool) := !(byOwnHand && hastensDeath)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-teradyon» then decide ((words.drop 22).take 3 = ["חנינא", "בן", "תרדיון"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 115).take 4 = ["ואל", "יחבל", "הוא", "בעצמו"]) ∧
    (accepts true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 146).take 8 = ["הרבה", "בשלהבת", "ונטל", "ספוגין", "של", "צמר", "מעל", "לבו"]) ∧
    (accepts false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NotByHisOwnHand
