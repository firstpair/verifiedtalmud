import VerifiedTalmud.Catalog
/-! 33a:1, 33a:2–3, 33a:6, 33a:7. Follow Rav Yitzḥak son of Rav Mesharshiya’s tree beyond four cubits from the base. On the return to vertical measure the bend and rise in handbreadths. For a low bend the remaining rise must exceed its shortfall from ten. Use Ulla’s case of a nine-handbreadth resting place used by the public for loads. On that assumption the horizontal part introduces a public domain along the proposed route. Check only that obstacle. In the baraita of Rabbi Yehuda HaNasi the later example uses a basket on the side of a tree. Assuming use of the sides is permitted rules out targeting that example on the stated ground. Under Ravina’s answer the earlier tree already has four. For the latter tree, take a section with one dimension still short of four and measure the basket’s contribution in that direction. -/
namespace Talmud.TheReturnToTheBaseOfTheTree
open Catalog

def paragraph1 : List String := ["ונתכוין", "לשבות", "בעיקרו", "ומאי", "למעלה", "ומאי", "למטה", "דהדר", "זקיף"]
def paragraph2 : List String := ["והא", "אי", "בעי", "מייתי", "לה", "דרך", "עליו"]
def paragraph3 : List String := ["כשרבים", "מכתפין", "עליו", "וכדעולא", "דאמר", "עולא", "עמוד", "תשעה", "ברשות", "הרבים", "ורבים", "מכתפין", "עליו", "וזרק", "ונח", "על", "גביו", "חייב:"]
def paragraph6 : List String := ["וחכ\"א", "אהייא", "אילימא", "אסיפא", "לימא", "קסברי", "רבנן", "צדדין", "אסורין", "אלא", "ארישא"]
def paragraph7 : List String := ["האי", "אילן", "היכי", "דמי", "אי", "דלית", "ביה", "ארבעה", "מקום", "פטור", "הוא", "ואי", "דאית", "ביה", "ארבעה", "כי", "נתנו", "בכלכלה", "מאי", "הוי"]
def context32bp10 : List String := ["אמר", "רב", "יצחק", "בריה", "דרב", "משרשיא", "הכא", "באילן", "הנוטה", "חוץ", "לארבע", "אמות", "עסקינן"]
def context33ap5 : List String := ["דתניא", "נתנו", "באילן", "למעלה", "מעשרה", "טפחים", "אין", "עירובו", "עירוב", "למטה", "מעשרה", "טפחים", "עירובו", "עירוב", "ואסור", "ליטלו", "בתוך", "שלשה", "מותר", "ליטלו", "נתנו", "בכלכלה", "ותלאו", "באילן", "אפילו", "למעלה", "מעשרה", "טפחים", "עירובו", "עירוב", "דברי", "רבי", "וחכמים", "אומרים", "כל", "מקום", "שאסור", "ליטלו", "אין", "עירובו", "עירוב"]
def context33ap8 : List String := ["אמר", "רבינא", "רישא", "דאית", "ביה", "ארבעה", "סיפא", "דלית", "ביה", "ארבעה", "וכלכלה", "משלימתו", "לארבעה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7

def route (passesHorizontal shoulder : Bool) := !(passesHorizontal && shoulder)
def targets (lastClause sidesAllowed : Bool) := !(lastClause && sidesAllowed)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-mesharshiyya» then decide ((context32bp10.drop 1).take 5 = ["רב", "יצחק", "בריה", "דרב", "משרשיא"]) else
  if p = «ulla» then decide ((words.drop 20).take 2 = ["דאמר", "עולא"]) else
  if p = «rabi» then decide ((context33ap5.drop 30).take 2 = ["דברי", "רבי"]) else
  if p = «ravina-(i)» then decide ((context33ap8.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem bend (bend rise : Nat) :
    (inPassage «rav-yitzhak-b-rav-mesharshiyya» = true ∧
     (words.drop 0).take 3 = ["ונתכוין", "לשבות", "בעיקרו"] ∧
     (words.drop 7).take 2 = ["דהדר", "זקיף"]) ∧
    (bend < 10 → (10 < bend + rise ↔ 10 - bend < rise)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem shoulder (p s : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 12).take 4 = ["מייתי", "לה", "דרך", "עליו"] ∧
     (words.drop 22).take 7 = ["עמוד", "תשעה", "ברשות", "הרבים", "ורבים", "מכתפין", "עליו"]) ∧
    (route p false ≠ route p s ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem attachment (lastPart : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 36).take 9 = ["אילימא", "אסיפא", "לימא", "קסברי", "רבנן", "צדדין", "אסורין", "אלא", "ארישא"]) ∧
    (targets lastPart true = true ↔ lastPart = false) := by
  refine ⟨by decide, ?_⟩
  cases lastPart <;> decide

theorem width (width extra : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (context33ap8.drop 10).take 3 = ["וכלכלה", "משלימתו", "לארבעה"] ∧
     (words.drop 49).take 7 = ["אי", "דלית", "ביה", "ארבעה", "מקום", "פטור", "הוא"] ∧
     (words.drop 56).take 9 = ["ואי", "דאית", "ביה", "ארבעה", "כי", "נתנו", "בכלכלה", "מאי", "הוי"]) ∧
    ((width < 4 ∧ 4 ≤ width + extra) ↔ 0 < 4 - width ∧ 4 - width ≤ extra) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheReturnToTheBaseOfTheTree
