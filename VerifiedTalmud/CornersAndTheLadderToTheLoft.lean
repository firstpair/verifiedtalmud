import VerifiedTalmud.Catalog
import VerifiedTalmud.TheMiddleHouseAndTheRoundWindow
/-! 76b:3, 76b:8, 76b:10. Use the stated approximation of seven fifths for the diagonal and three for the circle ratio. In fifths the increase is six times the side. For side four this produces sixteen and four fifths, still below Rabbi Yoḥanan’s figure. In Rava’s objection to Rav Naḥman both rules appear shared. The reply makes four by four common, retaining the ten-handbreadth height constraint only for courtyards in this pair. Rabbi Abba asks about access through the ceiling. The two possibilities differ at the center. Rav Yosef bar Minyumi transmits Rav Naḥman’s answer dispensing with even a temporary ladder. -/
namespace Talmud.CornersAndTheLadderToTheLoft
open Catalog

def paragraph3 : List String := ["ה\"מ", "עיגולא", "דנפיק", "מגו", "ריבועא", "אבל", "ריבועא", "דנפיק", "מגו", "עיגולא", "בעינן", "טפי", "מ\"ט", "משום", "מורשא", "דקרנתא"]
def paragraph8 : List String := ["תרגומא", "אחצירות", "והא", "אחד", "לי", "קתני", "תרגומא", "אד'", "על", "ד'"]
def paragraph10 : List String := ["כי", "אמרינן", "ביתא", "כמאן", "דמלי", "דמי", "הני", "מילי", "מן", "הצד", "אבל", "באמצע", "לא", "או", "דילמא", "לא", "שנא"]
def context76bp5 : List String := ["רבי", "יוחנן", "אמר", "כי", "דייני", "דקיסרי", "ואמרי", "לה", "כרבנן", "דקיסרי", "דאמרי", "עיגולא", "מגו", "ריבועא", "ריבעא", "ריבועא", "מגו", "עיגולא", "פלגא:"]
def context76bp6 : List String := ["פחות", "מד'", "על", "ד'", "וכו':", "אמר", "רב", "נחמן", "לא", "שנו", "אלא", "חלון", "שבין", "ב'", "חצירות", "אבל", "חלון", "שבין", "ב'", "בתים", "אפילו", "למעלה", "מעשרה", "נמי", "אם", "רצו", "לערב", "מערבין", "אחד", "מ\"ט", "ביתא", "כמאן", "דמלי", "דמי"]
def context76bp7 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "אחד", "לי", "חלון", "שבין", "ב'", "חצירות", "ואחד", "לי", "חלון", "שבין", "ב'", "בתים", "ואחד", "לי", "חלון", "שבין", "ב'", "עליות", "ואחד", "לי", "חלון", "שבין", "ב'", "גגין", "ואחד", "לי", "חלון", "שבין", "ב'", "חדרים", "כולן", "ד'", "על", "ד'", "בתוך", "עשרה"]
def context76bp9 : List String := ["בעא", "מיניה", "ר'", "אבא", "מרב", "נחמן", "לול", "הפתוח", "מן", "בית", "לעלייה", "צריך", "סולם", "קבוע", "להתירו", "או", "אין", "צריך", "סולם", "קבוע", "להתירו"]
def context76bp11 : List String := ["אמר", "ליה", "אינו", "צריך", "סבור", "מינה", "סולם", "קבוע", "הוא", "דאינו", "צריך", "הא", "סולם", "עראי", "צריך", "איתמר", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "אחד", "סולם", "קבוע", "ואחד", "סולם", "עראי", "אינו", "צריך:"]
def context76bp4 : List String := ["מכדי", "כל", "אמתא", "בריבוע", "אמתא", "ותרי", "חומשי", "באלכסונא", "בשיבסר", "נכי", "חומשא", "סגיא"]
def words : List String := paragraph3 ++ paragraph8 ++ paragraph10

def qualifies (houses large low : Bool) := large && (houses || low)
def requiresLadder (allSides center : Bool) := center && !allSides

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context76bp5.drop 1).take 2 = ["יוחנן", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context76bp6.drop 5).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rava» then decide ((context76bp7.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-abba» then decide ((context76bp9.drop 3).take 3 = ["אבא", "מרב", "נחמן"]) else
  if p = «rav-yosef-bar-minyumi» then decide ((context76bp11.drop 17).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  false

theorem diagonal (s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context76bp4.drop 4).take 4 = ["אמתא", "ותרי", "חומשי", "באלכסונא"] ∧
     (words.drop 5).take 7 = ["אבל", "ריבועא", "דנפיק", "מגו", "עיגולא", "בעינן", "טפי"] ∧
     (words.drop 13).take 3 = ["משום", "מורשא", "דקרנתא"]) ∧
    (TheMiddleHouseAndTheRoundWindow.circle (7*s) = 5*TheMiddleHouseAndTheRoundWindow.circle s + 6*s ∧ 3*(7*4) = 84 ∧ 84 < 5*24) := by
  refine ⟨by decide, ?_⟩
  unfold TheMiddleHouseAndTheRoundWindow.circle
  omega

theorem commonMeasure (big low : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 2 = ["תרגומא", "אחצירות"] ∧
     (words.drop 22).take 4 = ["תרגומא", "אד'", "על", "ד'"]) ∧
    (qualifies true big low ≠ qualifies false big low ↔ big = true ∧ low = false) := by
  refine ⟨by decide, ?_⟩
  cases big <;> cases low <;> decide

theorem opening (c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-bar-minyumi» = true ∧
     (context76bp11.drop 24).take 8 = ["אחד", "סולם", "קבוע", "ואחד", "סולם", "עראי", "אינו", "צריך:"] ∧
     (words.drop 32).take 11 = ["הני", "מילי", "מן", "הצד", "אבל", "באמצע", "לא", "או", "דילמא", "לא", "שנא"]) ∧
    ((requiresLadder false c ≠ requiresLadder true c ↔ c = true) ∧ requiresLadder true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CornersAndTheLadderToTheLoft
