import VerifiedTalmud.Catalog
/-! 125b:1–2, 125b:5, 125b:9–11, 125b:17. Measure in halves of an olive. With one half in each mode the result depends on whether both have the same legal description. Model a full measure by two portions. Touching only one is insufficient, while direct coverage of both reaches the measure even without literal touch. Exclude the lower arrangement treated as clothing. Above a handbreadth only Rava still calls directly aligned overshadowing contact in this comparison. For the outward opening even the first opinion leaves the house pure from what is inside and the contents pure from the house. Rabbi Yosei’s dissent must address another clause. -/
namespace Talmud.TouchAboveAndBetween
open Catalog

def paragraph1 : List String := ["הנוגע", "בכחצי", "זית", "ודבר", "אחר", "מאהיל", "עליו", "ועל", "כחצי", "זית", "טהור"]
def paragraph2 : List String := ["ואי", "חד", "שמא", "הוא", "אמאי", "טהור", "אלא", "קשיא", "רישא"]
def paragraph5 : List String := ["בשלמא", "במשא", "ובאהל", "הא", "קא", "טעין", "ליה", "לכוליה", "והא", "קא", "מאהיל", "אכוליה", "אלא", "נוגע", "הא", "לא", "נגע", "בכוליה", "אלא", "לאו", "ש\"מ", "מאי", "נוגע", "מאהיל"]
def paragraph9 : List String := ["פרסן", "על", "פני", "המת", "באויר", "הנוגע", "כנגד", "הנקב", "טמא", "שלא", "כנגד", "הנקב", "טהור"]
def paragraph10 : List String := ["ה\"ד", "אילימא", "למטה", "מטפח", "שלא", "כנגד", "הנקב", "אמאי", "טהור", "מת", "בכסותו", "הוא", "ומת", "בכסותו", "מטמא"]
def paragraph11 : List String := ["אלא", "לאו", "למעלה", "מטפח", "וקא", "קרי", "ליה", "נוגע"]
def paragraph17 : List String := ["וקתני", "סיפא", "העמידה", "בפתח", "ופתחה", "לחוץ", "טומאה", "בתוכה", "הבית", "טהור", "טומאה", "בבית", "מה", "שבתוכה", "טהור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph17
def context125bp3 : List String := ["אמר", "רבי", "זירא", "בטומאה", "רצוצה", "בין", "ב'", "מגדלים", "עסקינן", "ואין", "ביניהן", "פותח", "טפח", "דכולה", "נגיעה", "היא"]
def context125bp4 : List String := ["ומאן", "תנא", "דקרי", "לאהל", "נוגע", "ר'", "יוסי", "היא", "דתניא", "ר'", "יוסי", "אומר", "מלא", "תרווד", "רקב", "מטמא", "במגע", "ובמשא", "ובאהל"]
def context125bp8 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתנן", "ר'", "יוסי", "אומר", "חבילי", "מטה", "וסריגי", "חלונות", "חוצצין", "בין", "הבית", "לעלייה", "שלא", "להכניס", "טומאה", "לצד", "שני"]
def context125bp6 : List String := ["והא", "קתני", "נוגע", "והא", "קתני", "מאהיל", "אמר", "אביי", "למטה", "מטפח", "אהל", "נגיעה", "למעלה", "מטפח", "אהל", "גרידא"]
def context126ap1 : List String := ["ותני", "עלה", "רבי", "יוסי", "מטהר", "אהייא", "אילימא", "אסיפא", "ת\"ק", "נמי", "טהורי", "קא", "מטהר"]
def qualifying (same : Bool) (touched over : Nat) :=
  if same then decide (2 ≤ touched + over) else decide (2 ≤ touched ∨ 2 ≤ over)
def contact (rava low aligned : Bool) := aligned && (rava || low)
def throughDoor (outward : Bool) := (!outward,false)
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context125bp3.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context125bp4.drop 9).take 6 = ["ר'", "יוסי", "אומר", "מלא", "תרווד", "רקב"]) else
  if p = «rava» then decide ((context125bp8.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((context125bp6.drop 6).take 2 = ["אמר", "אביי"]) else
  false

theorem combineHalves  :
    (inPassage «rav-zera» = true ∧
     (words.drop 7).take 4 = ["ועל", "כחצי", "זית", "טהור"] ∧
     (words.drop 11).take 4 = ["ואי", "חד", "שמא", "הוא"]) ∧
    (qualifying true 1 1 = true ∧ qualifying false 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem dust  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 5 = ["נוגע", "הא", "לא", "נגע", "בכוליה"]) ∧
    (qualifying false 1 0 = false ∧ qualifying false 0 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem openings  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 49).take 4 = ["הנוגע", "כנגד", "הנקב", "טמא"] ∧
     (words.drop 66).take 3 = ["מת", "בכסותו", "הוא"] ∧
     (words.drop 72).take 4 = ["אלא", "לאו", "למעלה", "מטפח"]) ∧
    (contact true false true = true ∧ contact false false true = false ∧ contact true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem outward  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 82).take 4 = ["העמידה", "בפתח", "ופתחה", "לחוץ"]) ∧
    (((context126ap1.drop 8).take 5 = ["ת\"ק", "נמי", "טהורי", "קא", "מטהר"]) ∧ (throughDoor true = (false,false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TouchAboveAndBetween
