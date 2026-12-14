import VerifiedTalmud.Catalog
/-! 53b:17. In Ulla’s report of the question in Rome the first occurrence belongs to the announcement. The next follows the reference to Babylon. Check the sequence of the citations as supplied, without assuming the verses independently establish the interpretation. -/
namespace Talmud.MattiaTwoCitations
open Catalog

def words : List String := ["ופליגא", "דעולא", "דאמר", "עולא", "שאל", "רבי", "מתיא", "בן", "חרש", "את", "רבי", "שמעון", "בן", "יוחאי", "ברומי", "וכי", "מאחר", "שרבי", "אליעזר", "מלמדנו", "פעם", "ראשונה", "ושניה", "ארון", "גלה", "לבבל", "ראשונה", "הא", "דאמרן", "(דברי", "הימים", "ב", "לו,", "י)", "ויביאהו", "בבלה", "עם", "כלי", "חמדת", "בית", "ה'", "שניה", "מאי", "היא", "דכתיב", "(איכה", "א,", "ו)", "ויצא", "מבת", "ציון"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 21).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 1 = ["עולא"]) else
  if p = «rabbi-mattia-b-heresh» then decide ((words.drop 6).take 1 = ["מתיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["שמעון"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 3 = ["פעם", "ראשונה", "ושניה"] ∧
     (words.drop 26).take 3 = ["ראשונה", "הא", "דאמרן"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 25 ∧ 25 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 7 = ["ויביאהו", "בבלה", "עם", "כלי", "חמדת", "בית", "ה'"] ∧
     (words.drop 41).take 4 = ["שניה", "מאי", "היא", "דכתיב"]) ∧
    (34 < 41 ∧ 41 < 48) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MattiaTwoCitations
