import VerifiedTalmud.Catalog
/-! 25a:11–14. He asks whether he would then surely be born at a better time; told it is only possible, he says: if so, I do not want it. The first flag marks a mere possibility. God promises him thirteen rivers of pure balsam oil in the World-to-Come. -/
namespace Talmud.ElazarBenPedatAndTheThirteenRivers
open Catalog

def paragraph11 : List String := ["רבי", "אלעזר", "בן", "פדת", "דחיקא", "ליה", "מילתא", "טובא", "עבד", "מלתא", "ולא", "הוה", "ליה", "מידי", "למטעם", "שקל", "ברא", "דתומא", "ושדייה", "בפומיה", "חלש", "לביה", "ונים", "אזול", "רבנן", "לשיולי", "ביה", "חזיוהו", "דקא", "בכי", "וחייך", "ונפק", "צוציתא", "דנורא", "מאפותיה"]
def paragraph12 : List String := ["כי", "אתער", "אמרו", "ליה", "מ\"ט", "קבכית", "וחייכת", "אמר", "להו", "דהוה", "יתיב", "עמי", "הקב\"ה", "ואמרי", "ליה", "עד", "מתי", "אצטער", "בהאי", "עלמא", "ואמר", "לי", "אלעזר", "בני", "ניחא", "לך", "דאפכיה", "לעלמא", "מרישא", "אפשר", "דמתילדת", "בשעתא", "דמזוני"]
def paragraph13 : List String := ["אמרי", "לקמיה", "כולי", "האי", "ואפשר", "אמרי", "ליה", "דחיי", "טפי", "או", "דחיינא", "א\"ל", "דחיית", "אמרי", "לקמיה", "א\"כ", "לא", "בעינא"]
def paragraph14 : List String := ["אמר", "לי", "בהאי", "אגרא", "דאמרת", "לא", "בעינא", "יהיבנא", "לך", "לעלמא", "דאתי", "תליסרי", "נהרוותא", "דמשחא", "אפרסמון", "דכיין", "כפרת", "ודיגלת", "דמענגת", "בהו", "אמרי", "לקמיה", "האי", "ותו", "לא", "אמר", "לי", "ולחברך", "מאי", "יהיבנא", "אמרי", "ליה", "ואנא", "מגברא", "דלית", "ליה", "בעינא", "מחיין", "באסקוטלא", "אפותאי", "ואמר", "לי", "אלעזר", "ברי", "גירי", "בך", "גירי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev rivers (p : Person) (refused : Bool) : Nat := if p = «rabbi-elazar-b-pedat» ∧ refused = true then 13 else 0
abbrev accepts (onlyMaybeBetter : Bool) (wanted : Bool) : Bool := wanted && !onlyMaybeBetter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["רבי", "אלעזר", "בן", "פדת"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 81).take 5 = ["אמרי", "לקמיה", "א\"כ", "לא", "בעינא"]) ∧
    (accepts true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 97).take 4 = ["תליסרי", "נהרוותא", "דמשחא", "אפרסמון"]) ∧
    (rivers «rabbi-elazar-b-pedat» true = 13 ∧ rivers «rabbi-elazar-b-pedat» false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarBenPedatAndTheThirteenRivers
