import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 145b:11. The instruction pairs a positive direction to speak with clarity and a direction to refrain without it. A response obeys both clauses exactly when speaking tracks clarity. Always remaining silent avoids an unclear assertion but fails the positive part of Rabbi Yoḥanan’s direction precisely when the matter is clear. -/
namespace Talmud.YohananRequiresClarity
open Catalog

def words : List String := ["איתער", "בהו", "רבי", "יוחנן", "אמר", "להו", "דרדקי", "לא", "כך", "אמרתי", "לכם", "(משלי", "ז,", "ד)", "אמור", "לחכמה", "אחותי", "את", "אם", "ברור", "לך", "הדבר", "כאחותך", "שהיא", "אסורה", "לך", "אומרהו", "ואם", "לאו", "לא", "תאמרהו", "אמרו", "ליה", "ולימא", "לן", "מר", "איזה", "מהן", "מפני", "מה", "עופות", "שבבבל", "שמנים", "מפני", "שלא", "גלו", "שנאמר", "(ירמיהו", "מח,", "יא)", "שאנן", "מואב", "מנעוריו", "ושקט", "הוא", "אל", "שמריו", "ובגולה", "לא", "הלך"]

def conforms (clear speak : Bool) := if clear then speak else !speak

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 47).take 3 = ["(ירמיהו", "מח,", "יא)"]) else
  false

theorem textualCase (c s : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 13 = ["אם", "ברור", "לך", "הדבר", "כאחותך", "שהיא", "אסורה", "לך", "אומרהו", "ואם", "לאו", "לא", "תאמרהו"]) ∧
    (conforms c s = true ↔ s = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (c : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 5 = ["אומרהו", "ואם", "לאו", "לא", "תאמרהו"]) ∧
    (conforms c false = false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.YohananRequiresClarity
