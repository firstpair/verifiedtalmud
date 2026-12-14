import VerifiedTalmud.Catalog
/-! 134a:7–8. The flags record mastery of the great matter and of the small matter. The praise is that he left out neither. Code the Design of the Chariot as rank two and the legal discussions as rank one. The discussions are named after Abaye and Rava. -/
namespace Talmud.NeitherGreatNorSmallNeglected
open Catalog

def paragraph7 : List String := ["אמרו", "עליו", "על", "רבן", "יוחנן", "בן", "זכאי", "שלא", "הניח", "מקרא", "ומשנה", "גמרא", "הלכות", "ואגדות", "דקדוקי", "תורה", "ודקדוקי", "סופרים", "וקלין", "וחמורין", "וגזרות", "שוות", "ותקופות", "וגמטריאות", "ומשלות", "כובסים", "ומשלות", "שועלים", "שיחת", "שדים", "ושיחת", "דקלים", "ושיחת", "מלאכי", "השרת", "ודבר", "גדול", "ודבר", "קטן"]
def paragraph8 : List String := ["דבר", "גדול", "מעשה", "מרכבה", "ודבר", "קטן", "הויות", "דאביי", "ורבא", "לקיים", "מה", "שנאמר", "(משלי", "ח,", "כא)", "להנחיל", "אוהבי", "יש", "ואוצרותיהם", "אמלא"]

def words : List String := paragraph7 ++ paragraph8
abbrev neglected (great small : Bool) := !great || !small
abbrev rank (chariot : Bool) : Nat := if chariot then 2 else 1
abbrev debaters : List Person := [«abaye», «rava»]

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 3).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «abaye» then decide ((words.drop 46).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 47).take 1 = ["ורבא"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 4 = ["ודבר", "גדול", "ודבר", "קטן"]) ∧
    (neglected g s = false ↔ (g = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 9 = ["דבר", "גדול", "מעשה", "מרכבה", "ודבר", "קטן", "הויות", "דאביי", "ורבא"]) ∧
    (rank false < rank true ∧ debaters.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherGreatNorSmallNeglected
