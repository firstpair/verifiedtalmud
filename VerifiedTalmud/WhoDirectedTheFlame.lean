import VerifiedTalmud.Catalog
/-! 22b:6–7, 22b:11. For a bare coal requiring fanning or a live flame without additional fuel, compare Rabbi Yoḥanan’s intervention argument with Reish Lakish’s report of Ḥizkiya. Restrict the output to human courts. The verse begins with fire going out and closes by naming the kindler. The interpretive argument needs both the property description and the shift to personal agency. -/
namespace Talmud.WhoDirectedTheFlame
open Catalog

def paragraph6 : List String := ["ת\"ש", "השולח", "את", "הבעירה", "ביד", "חרש", "שוטה", "וקטן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]
def paragraph7 : List String := ["בשלמא", "למ\"ד", "אשו", "משום", "חציו", "חציו", "דחרש", "הוא", "אלא", "למאן", "דאמר", "אשו", "משום", "ממונו", "אילו", "מסר", "שורו", "לחרש", "שוטה", "וקטן", "הכי", "נמי", "דלא", "מיחייב"]
def paragraph11 : List String := ["מתניתא", "דתניא", "פתח", "הכתוב"]
def context22bp8 : List String := ["הא", "אתמר", "עלה", "אמר", "ריש", "לקיש", "משמיה", "דחזקיה", "לא", "שנו", "אלא", "כשמסר", "לו", "גחלת", "וליבה", "אבל", "מסר", "לו", "שלהבת", "חייב", "מאי", "טעמא", "ברי", "היזיקא"]
def context22bp9 : List String := ["ורבי", "יוחנן", "אמר", "אפילו", "שלהבת", "פטור", "קסבר", "צבתא", "דחרש", "קא", "גרים", "לא", "מיחייב", "עד", "דמסר", "ליה", "גווזא", "סילתא", "ושרגא"]
def context22bp10 : List String := ["אמר", "רבא", "קרא", "ומתניתא", "מסייע", "ליה", "לרבי", "יוחנן", "קרא", "דכתיב", "(שמות", "כב,", "ה)", "כי", "תצא", "אש", "תצא", "מעצמה", "ישלם", "המבעיר", "את", "הבערה", "ש\"מ", "אשו", "משום", "חציו"]
def context23ap1 : List String := ["בנזקי", "ממונו", "וסיים", "בנזקי", "גופו", "לומר", "לך", "אשו", "משום", "חציו"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph11

def earthly (propertyView liveFlame : Bool) := propertyView && liveFlame
def arrowClue (startsAsProperty endsAsAgent : Bool) := startsAsProperty && endsAsAgent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context22bp8.drop 3).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context22bp8.drop 6).take 2 = ["משמיה", "דחזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context22bp9.drop 0).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rava» then decide ((context22bp10.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem twoCases (live : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 8).take 6 = ["פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"] ∧
     (words.drop 28).take 6 = ["אילו", "מסר", "שורו", "לחרש", "שוטה", "וקטן"]) ∧
    ((earthly true live ≠ earthly false live ↔ live = true) ∧ earthly false false = false) := by
  refine ⟨by decide, ?_⟩
  cases live <;> decide

theorem proofText (initial finalWord : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context23ap1.drop 2).take 8 = ["וסיים", "בנזקי", "גופו", "לומר", "לך", "אשו", "משום", "חציו"] ∧
     (words.drop 38).take 4 = ["מתניתא", "דתניא", "פתח", "הכתוב"]) ∧
    ((arrowClue initial finalWord = true ↔ initial = true ∧ finalWord = true)) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> cases finalWord <;> decide

end Talmud.WhoDirectedTheFlame
