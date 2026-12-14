import VerifiedTalmud.Catalog
/-! 12b:1. Rav Kahana, who has namesakes and is left unnamed, reports the answer of both households. The first flag marks asking the household, the second a sage who is stringent with himself. A sage’s own answer shows his practice only if he is not stringent with himself; the household’s report shows it in either case. -/
namespace Talmud.AskingTheHouseholds
open Catalog

def words : List String := ["א\"ל", "סודני", "לא", "דמגניא", "באפיה", "אמר", "רב", "כהנא", "שאלתינהו", "לאינשי", "ביתיה", "דרב", "פפא", "ודרב", "הונא", "בריה", "דרב", "יהושע", "כי", "אתו", "רבנן", "מבי", "רב", "מצרכי", "לכו", "בדיקה", "ואמרו", "לי", "לא", "ולישיילינהו", "לדידהו", "דילמא", "אינהו", "קא", "מחמירי", "אנפשייהו"]

abbrev requiredExam (p : Person) : Option Bool := if p = «rav-pappa» then some false else if p = «rav-huna-b-r-yehoshua» then some false else none
abbrev revealsPractice (askedHousehold strictOnSelf : Bool) := askedHousehold || !strictOnSelf

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["ביתיה", "דרב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 13).take 5 = ["ודרב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 23).take 6 = ["מצרכי", "לכו", "בדיקה", "ואמרו", "לי", "לא"]) ∧
    (requiredExam «rav-pappa» = some false ∧ requiredExam «rav-huna-b-r-yehoshua» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 31).take 5 = ["דילמא", "אינהו", "קא", "מחמירי", "אנפשייהו"]) ∧
    (revealsPractice true s = true ∧ revealsPractice false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AskingTheHouseholds
