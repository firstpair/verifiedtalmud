import VerifiedTalmud.Catalog
/-! 7a:4–6. The first flag marks the main day of the Festival, the second a pilgrim who brought an offering. They differ only on the other days, when he came without one. The record stores each view: Rabbi Yoḥanan holds that appearing in the courtyard suffices, and Reish Lakish that every appearance needs an offering. -/
namespace Talmud.AppearanceInTheCourtyard
open Catalog

def paragraph4 : List String := ["בעיקר", "הרגל", "כולי", "עלמא", "לא", "פליגי", "דראיית", "פנים", "בקרבן", "כי", "פליגי", "בשאר", "ימות", "הרגל", "כל", "היכא", "דאתא", "ואייתי", "כולי", "עלמא", "לא", "פליגי", "דמקבלינן", "מיניה", "כי", "פליגי", "דאתא", "ולא", "אייתי"]
def paragraph5 : List String := ["דר'", "יוחנן", "סבר", "ראיית", "פנים", "בעזרה", "דכל", "אימת", "דאתי", "לא", "צריך", "לאתויי", "ריש", "לקיש", "אמר", "ראיית", "פנים", "בקרבן", "דכל", "אימת", "דאתי", "צריך", "לאתויי"]
def paragraph6 : List String := ["איתיביה", "ריש", "לקיש", "לרבי", "יוחנן", "(שמות", "כג,", "טו)", "ולא", "יראו", "פני", "ריקם", "אמר", "ליה", "בעיקר", "הרגל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev disputed (mainDay brought : Bool) := !mainDay && !brought
abbrev mustBring (p : Person) : Option Bool := if p = «rabbi-yochanan-b-napacha» then some false else if p = «rabbi-shimon-b-lakish» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 55).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 41).take 6 = ["ריש", "לקיש", "אמר", "ראיית", "פנים", "בקרבן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 5 = ["כי", "פליגי", "דאתא", "ולא", "אייתי"]) ∧
    (disputed true b = false ∧ disputed false true = false ∧ disputed false false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 9 = ["ראיית", "פנים", "בעזרה", "דכל", "אימת", "דאתי", "לא", "צריך", "לאתויי"]) ∧
    (mustBring «rabbi-yochanan-b-napacha» = some false ∧ mustBring «rabbi-shimon-b-lakish» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppearanceInTheCourtyard
