import VerifiedTalmud.Catalog
/-! 41a:11–12. Two distinct disputes on either side of the mishna boundary. -/
namespace Talmud.DesignatedFieldAndAlternatingService
open Catalog

def paragraph11 : List String := ["תניא", "אידך", "העושה", "שדהו", "אפותיקי", "לבע\"ח", "ולכתובת", "אשה", "גובין", "משאר", "נכסים", "רשב\"ג", "אומר", "בעל", "חוב", "גובה", "משאר", "נכסים", "אשה", "אינה", "גובה", "משאר", "נכסים", "שאין", "דרכה", "של", "אשה", "לחזר", "על", "בתי", "דינין:"]
def paragraph12 : List String := ["מתני׳", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "ב\"ה", "ב\"ש", "אומרים", "תקנתם", "את", "רבו", "ואת", "עצמו", "לא", "תקנתם", "לישא", "שפחה", "אי", "אפשר", "שכבר", "חציו", "בן", "חורין"]

def words : List String := paragraph11 ++ paragraph12
abbrev other2054 (special marriage : Bool) := !(special && marriage)
abbrev remedied2054 (days marriage : Bool) := days && marriage

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 1 = ["רשב\"ג"]) else
  if p = «hillel» then decide ((words.drop 48).take 1 = ["ב\"ה"]) else
  if p = «shammai» then decide ((words.drop 49).take 1 = ["ב\"ש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 10 = ["בעל", "חוב", "גובה", "משאר", "נכסים", "אשה", "אינה", "גובה", "משאר", "נכסים"]) ∧
    (other2054 true m ≠ other2054 false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 38).take 9 = ["עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד"] ∧
     (words.drop 51).take 7 = ["תקנתם", "את", "רבו", "ואת", "עצמו", "לא", "תקנתם"] ∧
     (words.drop 58).take 4 = ["לישא", "שפחה", "אי", "אפשר"]) ∧
    (remedied2054 d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DesignatedFieldAndAlternatingService
