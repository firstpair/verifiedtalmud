import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.OpenSpaceAroundLeviteCities
/-! 56b:8, 56b:10. In Rava’s account from bar Adda the surveyor, compare the open ring with the entire boundary and then include the city. The fraction exceeds one third at first and is exactly one third with the city. The tradent’s patronymic is preserved without further identification. Apply the passage’s approximation by subtracting one quarter of the twelve million square cubits of open land. Keep the thirty-six million of the full square as denominator. This is the stated convention for the estimate. -/
namespace Talmud.QuarterOfTheLeviteCity
open Catalog

def paragraph8 : List String := ["נמצא", "מגרש", "רביע", "טפי", "מתלתא", "נינהו"]
def paragraph10 : List String := ["מי", "סברת", "בריבועא", "קאמר", "בעיגולא", "קאמר"]

def words : List String := paragraph8 ++ paragraph10
def context56bp7 : List String := ["רביע", "פלגא", "הוי", "אמר", "רבא", "בר", "אדא", "משוחאה", "אסברה", "לי", "משכחת", "לה", "במתא", "דהויא", "תרי", "אלפי", "אתרי", "אלפי", "תחום", "כמה", "הויא", "שיתסר", "קרנות", "כמה", "הויין", "שיתסר", "דל", "תמניא", "דתחומין", "וארבעה", "דקרנות", "כמה", "הוי", "תריסר"]
def context56bp5 : List String := ["תניא", "אמר", "רבי", "אליעזר", "ברבי", "יוסי", "תחום", "ערי", "לוים", "אלפים", "אמה", "צא", "מהן", "אלף", "אמה", "מגרש", "נמצא", "מגרש", "רביע", "והשאר", "שדות", "וכרמים"]
def context56bp9 : List String := ["אייתי", "ארבעה", "דמתא", "שדי", "עלייהו", "אכתי", "תילתא", "הוי"]
def context56bp11 : List String := ["כמה", "מרובע", "יתר", "על", "העגול", "רביע", "דל", "רביע", "מינייהו", "פשו", "להו", "תשעה", "ותשעה", "מתלתין", "ושיתא", "ריבעא", "הוי"]
open OpenSpaceAroundLeviteCities
def openSquare := ringArea 2000 1000
def wholeSquare := ringArea 2000 2000 + 2000 * 2000
def circularEstimate (area : Nat) := area - area / 4
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context56bp7.drop 3).take 2 = ["אמר", "רבא"]) else
  if p = «bar-adda-the-surveyor» then decide ((context56bp7.drop 5).take 3 = ["בר", "אדא", "משוחאה"]) else
  if p = «eliezer-son-of-yosei-levite-cities» then decide ((context56bp5.drop 2).take 4 = ["רבי", "אליעזר", "ברבי", "יוסי"]) else
  false

theorem squareObjection  :
    (inPassage «rava» = true ∧
     inPassage «bar-adda-the-surveyor» = true ∧
     inPassage «eliezer-son-of-yosei-levite-cities» = true ∧
     (words.drop 0).take 6 = ["נמצא", "מגרש", "רביע", "טפי", "מתלתא", "נינהו"]) ∧
    (((context56bp9.drop 0).take 5 = ["אייתי", "ארבעה", "דמתא", "שדי", "עלייהו"]) ∧ (3 * openSquare > ringArea 2000 2000 ∧ 3 * openSquare = wholeSquare)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem roundEstimate  :
    (inPassage «rava» = true ∧
     inPassage «bar-adda-the-surveyor» = true ∧
     (words.drop 6).take 6 = ["מי", "סברת", "בריבועא", "קאמר", "בעיגולא", "קאמר"]) ∧
    (((context56bp11.drop 9).take 8 = ["פשו", "להו", "תשעה", "ותשעה", "מתלתין", "ושיתא", "ריבעא", "הוי"]) ∧ (circularEstimate openSquare = 9000000 ∧ 4 * circularEstimate openSquare = wholeSquare)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuarterOfTheLeviteCity
