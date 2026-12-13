import VerifiedTalmud.Catalog
/-! 56b:18–19. Both uses of our generation follow the comparison with Josiah in his generation, with the marker of the alternative family tradition between them. The expression for one more immediately precedes the second occurrence of our generation. The alternative reading marker belongs to the earlier span. -/
namespace Talmud.RavAndYosefCountTheirContemporaries
open Catalog

def paragraph18 : List String := ["ופליגא", "דרב", "דאמר", "רב", "אין", "לך", "גדול", "בבעלי", "תשובה", "יותר", "מיאשיהו", "בדורו", "ואחד", "בדורנו", "ומנו", "אבא", "אבוה", "דרבי", "ירמיה", "בר", "אבא", "ואמרי", "לה", "אחא", "אחוה", "דאבא", "אבוה", "דרב", "ירמיה", "בר", "אבא", "דאמר", "מר", "רבי", "אבא", "ואחא", "אחי", "הוו"]
def paragraph19 : List String := ["אמר", "רב", "יוסף", "ועוד", "אחד", "בדורנו", "ומנו", "עוקבן", "בר", "נחמיה", "ריש", "גלותא", "והיינו.", "נתן", "דצוציתא", "אמר", "רב", "יוסף", "הוה", "יתיבנא", "בפירקא", "והוה", "קא", "מנמנם", "וחזאי", "בחילמא", "דקא", "פשט", "ידיה", "וקבליה:"]

def words : List String := paragraph18 ++ paragraph19
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 13).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["דאמר", "רב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 39).take 2 = ["רב", "יוסף"]) else
  if p = «josiah» then decide ((words.drop 10).take 1 = ["מיאשיהו"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «josiah» = true ∧
     (words.drop 9).take 3 = ["יותר", "מיאשיהו", "בדורו"] ∧
     (words.drop 12).take 2 = ["ואחד", "בדורנו"] ∧
     (words.drop 41).take 3 = ["ועוד", "אחד", "בדורנו"]) ∧
    (hits.length = 2 ∧ 11 < hits.headD 0 ∧ hits.headD 0 < 21 ∧ 21 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «josiah» = true ∧
     (words.drop 21).take 2 = ["ואמרי", "לה"] ∧
     (words.drop 38).take 6 = ["אמר", "רב", "יוסף", "ועוד", "אחד", "בדורנו"] ∧
     (words.drop 44).take 4 = ["ומנו", "עוקבן", "בר", "נחמיה"]) ∧
    (41 + 2 = hits.getLast?.getD 0 ∧ 21 < 38) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndYosefCountTheirContemporaries
