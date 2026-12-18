import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 18b:12. Mar Zutra reports Rav Huna’s ruling to complete the fast.
MODEL: Assume an applicable communal fast already begun. Use nightfall as the target and take a proposed release time plus any extension.
-/
namespace Talmud.CompletionOnFestival
open Catalog

def test (v w : Person) (n e x : Nat) := v=«mar-zutra» ∧ w=«rav-huna» ∧ (e+x≥n)

def attribution12 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "זו", "דברי", "רבי", "מאיר", "שאמר", "משום", "רבן", "(שמעון", "בן)", "גמליאל", "אבל", "חכמים", "אומרים", "מתענה", "ומשלים", "דרש", "מר", "זוטרא", "משמיה", "דרב", "הונא", "הלכה", "מתענה", "ומשלים:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution12.drop 3).take 3 = ["אמר", "רב", "זו"]) else
  if p = «rabbi-meir» then decide ((attribution12.drop 7).take 2 = ["רבי", "מאיר"]) else
  if p = «rabban-gamliel» then decide ((attribution12.drop 11).take 4 = ["רבן", "(שמעון", "בן)", "גמליאל"]) else
  false

theorem criterion (n e x : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabban-gamliel» = true) ∧
    (test «mar-zutra» «rav-huna» n e x ↔ n-e≤x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«mar-zutra»,«rav-huna»] at * <;> grind

theorem boundary (n e a x : Nat) (h : e≤n) (q : a≤n-e) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((test «mar-zutra» «rav-huna» n (e+a) x ↔ n-e-a≤x) ∧ (n-(e+a))+a=n-e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«mar-zutra»,«rav-huna»] at * <;> grind

end Talmud.CompletionOnFestival
