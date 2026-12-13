import VerifiedTalmud.Catalog
/-! 65b:10–11. Take only the two proposed reasons as possible explanations. Without excluding illness, the grant alone leaves open the possibility that only the mother needs it. Fix nursing throughout and apply the wine allowance under either explanation. Exchanging the two grounds preserves both grants. -/
namespace Talmud.JoshuaNursingAlternatives
open Catalog

def paragraph10 : List String := ["ממאי", "מדקתני", "היתה", "מניקה", "פוחתין", "לה", "ממעשה", "ידיה", "ומוסיפין", "לה", "על", "מזונותיה", "מ\"ט", "לאו", "משום", "דבעי", "למיכל", "בהדה", "ודלמא", "משום", "דחולה", "היא"]
def paragraph11 : List String := ["אם", "כן", "ליתני", "אם", "היתה", "חולה", "מאי", "אם", "היתה", "מניקה", "ודלמא", "הא", "קא", "משמע", "לן", "דסתם", "מניקות", "חולות", "נינהו", "איתמר", "אמר", "רבי", "יהושע", "בן", "לוי", "מוסיפין", "לה", "יין", "שהיין", "יפה", "לחלב:"]

def words : List String := paragraph10 ++ paragraph11
abbrev explains (child illness : Bool) := child = true ∨ illness = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 46).take 1 = ["לוי"]) else
  false

theorem textualCase (illness : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 14).take 4 = ["משום", "דבעי", "למיכל", "בהדה"] ∧
     (words.drop 18).take 4 = ["ודלמא", "משום", "דחולה", "היא"]) ∧
    ((∀ child : Bool, explains child illness → child = true) ↔ illness = false) := by
  refine ⟨by decide, ?_⟩
  cases illness <;> decide

theorem consequence (child illness wine : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 37).take 4 = ["דסתם", "מניקות", "חולות", "נינהו"] ∧
     (words.drop 42).take 8 = ["אמר", "רבי", "יהושע", "בן", "לוי", "מוסיפין", "לה", "יין"]) ∧
    ((explains child illness ∧ wine = true) ↔ (explains illness child ∧ wine = true)) := by
  refine ⟨by decide, ?_⟩
  cases child <;> cases illness <;> cases wine <;> decide

end Talmud.JoshuaNursingAlternatives
