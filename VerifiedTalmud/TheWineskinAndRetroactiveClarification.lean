import VerifiedTalmud.Catalog
/-! 26a:1–3. Hold fulfillment of the condition fixed. Compare the actor’s decision with another person’s decision. Model the objection addressed to Rabbi Meir. Risk denotes treating possible loss before separation as a reason to withhold permission. -/
namespace Talmud.TheWineskinAndRetroactiveClarification
open Catalog

def paragraph1 : List String := ["לא", "רצה", "האב", "אינה", "מקודשת"]
def paragraph2 : List String := ["אמר", "ליה", "בין", "לר'", "יהודה", "בין", "לר\"ש", "לא", "שנא", "תולה", "בדעת", "עצמו", "ולא", "שנא", "תולה", "בדעת", "אחרים", "אית", "להו", "ברירה"]
def paragraph3 : List String := ["והתם", "כדקתני", "טעמא", "אמרו", "לו", "לר\"מ", "אי", "אתה", "מודה", "שמא", "יבקע", "הנוד", "ונמצא", "זה", "שותה", "טבלים", "למפרע", "אמר", "להם", "לכשיבקע:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev clarified (_others : Bool) (completed : Bool) := completed
abbrev secure (accepts risk : Bool) := accepts && !risk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["לר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["לר\"ש"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["לא", "רצה", "האב", "אינה", "מקודשת"] ∧
     (words.drop 12).take 13 = ["לא", "שנא", "תולה", "בדעת", "עצמו", "ולא", "שנא", "תולה", "בדעת", "אחרים", "אית", "להו", "ברירה"]) ∧
    (clarified true c = clarified false c ∧ clarified true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 8 = ["שמא", "יבקע", "הנוד", "ונמצא", "זה", "שותה", "טבלים", "למפרע"] ∧
     (words.drop 42).take 3 = ["אמר", "להם", "לכשיבקע:"]) ∧
    (secure true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheWineskinAndRetroactiveClarification
