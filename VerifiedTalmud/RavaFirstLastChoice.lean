import VerifiedTalmud.Catalog
/-! 62a:2. Index the available candidates from one. Use the last position for Rav Shimi’s report. Start with n candidates, then add one. Compare positions without adjudicating the reports. -/
namespace Talmud.RavaFirstLastChoice
open Catalog

def words : List String := ["איתמר", "רב", "פפי", "משמיה", "דרבא", "אמר", "ראשון", "משלח", "ורב", "שימי", "משמיה", "דרבא", "אמר", "אחרון", "משלח", "בשלמא", "רב", "שימי", "(בר", "אשי)", "משמיה", "דרבא", "דאמר", "אחרון", "משלח", "קסבר", "הואיל", "וגמר", "בו", "כפרה", "אלא", "רב", "פפי", "משמיה", "דרבא", "מאי", "קסבר", "סבר", "לה", "כרבי", "יוסי", "דאמר", "מצוה", "בראשון"]

def pick (last : Bool) (n : Nat) := if last then n else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 9).take 1 = ["שימי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 6).take 2 = ["ראשון", "משלח"] ∧
     (words.drop 13).take 2 = ["אחרון", "משלח"]) ∧
    (0 < n → (pick true n = pick false n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [pick]

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 26).take 4 = ["הואיל", "וגמר", "בו", "כפרה"] ∧
     (words.drop 42).take 2 = ["מצוה", "בראשון"]) ∧
    (pick true (n+1) - pick false (n+1) = n) := by
  refine ⟨by decide, ?_⟩
  simp [pick]

end Talmud.RavaFirstLastChoice
