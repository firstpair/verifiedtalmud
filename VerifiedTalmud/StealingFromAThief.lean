import VerifiedTalmud.Catalog
/-! 69b:7–8. The flags mark that the claimant owns the item and that it is in his possession. One who steals from a thief pays double to no one: the first thief does not own it, and the owner does not possess it. Rabbi Yoḥanan infers that double payment requires both ownership and possession: the thief lacks ownership, the owner lacks possession. -/
namespace Talmud.StealingFromAThief
open Catalog

def paragraph7 : List String := ["ורבי", "יוחנן", "סתמא", "אחרינא", "אשכח", "דתנן", "אין", "הגונב", "אחר", "הגנב", "משלם", "תשלומי", "כפל", "אמאי", "בשלמא", "לגנב", "ראשון", "לא", "משלם", "(שמות", "כב,", "ו)", "וגונב", "מבית", "האיש", "ולא", "מבית", "הגנב", "אלא", "לבעלים", "נשלם"]
def paragraph8 : List String := ["אלא", "לאו", "ש\"מ", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו"]

def words : List String := paragraph7 ++ paragraph8
abbrev doublePaidTo (owns possesses : Bool) : Bool := owns && possesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["אין", "הגונב", "אחר", "הגנב", "משלם", "תשלומי", "כפל"]) ∧
    (doublePaidTo false true = false ∧ doublePaidTo o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 8 = ["זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו"]) ∧
    (doublePaidTo true true = true ∧ doublePaidTo false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.StealingFromAThief
