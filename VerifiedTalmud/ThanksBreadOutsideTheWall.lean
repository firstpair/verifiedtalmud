import VerifiedTalmud.Catalog
/-! 63b:2–3. If the bread is outside the wall when the offering is slaughtered, the bread is not consecrated; outside the wall of Beit Pagei both Sages agree. The flags: beyond the courtyard wall, beyond Beit Pagei, and whether the bread must be adjacent. Rabbi Yoḥanan reads the wall as Beit Pagei, so bread outside the courtyard is still consecrated; Reish Lakish requires the bread to be adjacent, so outside the courtyard wall it is not. -/
namespace Talmud.ThanksBreadOutsideTheWall
open Catalog

def paragraph2 : List String := ["דתנן", "השוחט", "תודה", "לפנים", "ולחומה", "חוץ", "לחומה", "לא", "קדש", "הלחם"]
def paragraph3 : List String := ["מאי", "חוץ", "לחומה", "רבי", "יוחנן", "אמר", "חוץ", "לחומת", "בית", "פאגי", "אבל", "חוץ", "לחומת", "העזרה", "קדיש", "ולא", "בעינן", "על", "בסמוך", "רבי", "שמעון", "בן", "לקיש", "אמר", "אפילו", "חוץ", "לחומת", "עזרה", "לא", "קדיש", "אלמא", "בעינן", "על", "בסמוך"]

def words : List String := paragraph2 ++ paragraph3
abbrev holyBread (beyondCourtyard beyondBeitPagei needAdjacent : Bool) := !beyondBeitPagei && (!needAdjacent || !beyondCourtyard)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 29).take 5 = ["רבי", "שמעון", "בן", "לקיש", "אמר"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 9 = ["השוחט", "תודה", "לפנים", "ולחומה", "חוץ", "לחומה", "לא", "קדש", "הלחם"]) ∧
    (holyBread c true a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 6 = ["אפילו", "חוץ", "לחומת", "עזרה", "לא", "קדיש"]) ∧
    (holyBread true false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThanksBreadOutsideTheWall
