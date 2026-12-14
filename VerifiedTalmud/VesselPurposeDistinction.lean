import VerifiedTalmud.Catalog
/-! 7a:3. For this material compare only fitness to offer with susceptibility to disqualification. True indicates the offering question. Test a constant reply against both halves of Rabbi Yoḥanan’s clarified distinction. -/
namespace Talmud.VesselPurposeDistinction
open Catalog

def words : List String := ["הא", "מדעת", "מקדשין", "והא", "בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן", "כלי", "שרת", "מהו", "שיקדשו", "פסולין", "לכתחילה", "ליקרב", "ואמר", "ליה", "אין", "מקדשין", "אמר", "ליה", "אין", "מקדשין", "ליקרב", "אבל", "מקדשין", "ליפסל"]

abbrev ruling (forOffering : Bool) := !forOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 6 = ["אין", "מקדשין", "ליקרב", "אבל", "מקדשין", "ליפסל"]) ∧
    ((ruling a = false ∧ ruling b = true) ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (answer : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["כלי", "שרת", "מהו", "שיקדשו", "פסולין"]) ∧
    (answer ≠ ruling true ∨ answer ≠ ruling false) := by
  refine ⟨by decide, ?_⟩
  cases answer <;> decide

end Talmud.VesselPurposeDistinction
