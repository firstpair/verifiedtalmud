import VerifiedTalmud.Catalog
/-! 14b:11. The three unprefixed occurrences are separated by the proposal to move Job and the explanation of suffering with a future. The chronology argument involving Moses comes first. Rabbi Yoḥanan’s explanation follows the objection and leads to the reference to David. -/
namespace Talmud.RuthThreeRoles
open Catalog

def words : List String := ["סידרן", "של", "כתובים", "רות", "וספר", "תהלים", "ואיוב", "ומשלי", "קהלת", "שיר", "השירים", "וקינות", "דניאל", "ומגילת", "אסתר", "עזרא", "ודברי", "הימים", "ולמאן", "דאמר", "איוב", "בימי", "משה", "היה", "ליקדמיה", "לאיוב", "ברישא", "אתחולי", "בפורענותא", "לא", "מתחלינן", "רות", "נמי", "פורענות", "היא", "פורענות", "דאית", "ליה", "אחרית", "דאמר", "רבי", "יוחנן", "למה", "נקרא", "שמה", "רות", "שיצא", "ממנה", "דוד", "שריוהו", "להקב\"ה", "בשירות", "ותושבחות"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 3).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «ruth» then decide ((words.drop 3).take 1 = ["רות"]) else
  if p = «moses» then decide ((words.drop 22).take 1 = ["משה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 1 = ["יוחנן"]) else
  if p = «king-david» then decide ((words.drop 48).take 1 = ["דוד"]) else
  false

theorem textualCase  :
    (inPassage «ruth» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 0).take 4 = ["סידרן", "של", "כתובים", "רות"] ∧
     (words.drop 31).take 3 = ["רות", "נמי", "פורענות"] ∧
     (words.drop 42).take 4 = ["למה", "נקרא", "שמה", "רות"]) ∧
    (hits = [3, 31, 45]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ruth» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 20).take 3 = ["איוב", "בימי", "משה"] ∧
     (words.drop 39).take 3 = ["דאמר", "רבי", "יוחנן"] ∧
     (words.drop 46).take 3 = ["שיצא", "ממנה", "דוד"]) ∧
    (20 < hits[1]?.getD 0 ∧ hits[1]?.getD 0 < 39 ∧ hits.getLast?.getD 0 < 46) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RuthThreeRoles
