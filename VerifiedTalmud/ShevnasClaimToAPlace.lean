import VerifiedTalmud.Catalog
/-! 26a:24. The aligned account identifies Shevna as the subject and Isaiah as the prophet. Read what and whom as challenges to standing and connection to the house of David. A carved grave alone establishes neither. Model the announced displacement as defeating the plan regardless of how far the work has gone. -/
namespace Talmud.ShevnasClaimToAPlace
open Catalog

def words : List String := ["הלך", "לחצוב", "לו", "קבר", "בקברי", "בית", "דוד", "בא", "נביא", "ואמר", "לו", "(ישעיהו", "כב,", "טז)", "מה", "לך", "פה", "ומי", "לך", "פה", "כי", "חצבת", "לך", "פה", "קבר", "הנה", "ה'", "מטלטלך", "טלטלה", "גבר"]

abbrev grounded1311 (standing kin : Bool) := standing || kin
abbrev remains1311 (carved displaced : Bool) := carved && !displaced

def inPassage (p : Person) : Bool :=
  if p = «shevna» then decide ((words.drop 0).take 1 = ["הלך"]) else
  if p = «king-david» then decide ((words.drop 6).take 1 = ["דוד"]) else
  if p = «isaiah» then decide ((words.drop 8).take 1 = ["נביא"]) else
  false

theorem textualCase  :
    (inPassage «shevna» = true ∧
     inPassage «king-david» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 7 = ["הלך", "לחצוב", "לו", "קבר", "בקברי", "בית", "דוד"] ∧
     (words.drop 14).take 6 = ["מה", "לך", "פה", "ומי", "לך", "פה"]) ∧
    (grounded1311 false false = false ∧ remains1311 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «shevna» = true ∧
     inPassage «king-david» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 20).take 8 = ["כי", "חצבת", "לך", "פה", "קבר", "הנה", "ה'", "מטלטלך"]) ∧
    (remains1311 c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShevnasClaimToAPlace
