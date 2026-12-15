import VerifiedTalmud.Catalog
/-! 35b:19. Use the first coordinate for sustaining and the second for gladdening. The reply rejects the exclusive inference drawn from the verse. Bread shares the first property. Only wine has both according to this answer. -/
namespace Talmud.WineAndBreadAfterTheVerseObjection
open Catalog

def words : List String := ["ומי", "סעיד", "כלל", "והכתיב", "(תהלים", "קד,", "טו)", "ויין", "ישמח", "לבב", "אנוש", "ולחם", "לבב", "אנוש", "יסעד", "וגו'", "נהמא", "הוא", "דסעיד", "חמרא", "לא", "סעיד", "אלא", "חמרא", "אית", "ביה", "תרתי", "סעיד", "ומשמח", "נהמא", "מסעד", "סעיד", "שמוחי", "לא", "משמח"]

abbrev properties78 (wine : Bool) := (true, wine)

theorem textualCase (a b : Bool) :
    ((words.drop 16).take 6 = ["נהמא", "הוא", "דסעיד", "חמרא", "לא", "סעיד"] ∧
     (words.drop 22).take 7 = ["אלא", "חמרא", "אית", "ביה", "תרתי", "סעיד", "ומשמח"]) ∧
    ((properties78 a).1 = (properties78 b).1 ∧ (properties78 a).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (w : Bool) :
    ((words.drop 27).take 2 = ["סעיד", "ומשמח"] ∧
     (words.drop 29).take 6 = ["נהמא", "מסעד", "סעיד", "שמוחי", "לא", "משמח"]) ∧
    (((properties78 w).1 && (properties78 w).2) = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WineAndBreadAfterTheVerseObjection
