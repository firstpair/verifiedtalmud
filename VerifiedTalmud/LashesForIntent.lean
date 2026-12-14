import VerifiedTalmud.Catalog
/-! 29b:8–9. Rav Mari teaches the statement in the name of Rabbi Yannai. Rav Mari is not linked because the catalog does not settle which sage of that name spoke with Rav Ashi. Rav Ashi objects that intent involves no action. The answer assigns the teaching to Rabbi Yehuda. -/
namespace Talmud.LashesForIntent
open Catalog

def paragraph8 : List String := ["ורב", "מרי", "מתני", "אמר", "רבי", "ינאי", "מנין", "למחשב", "בקדשים", "שהוא", "לוקה", "ת\"ל", "(ויקרא", "ז,", "יח)", "לא", "יחשב"]
def paragraph9 : List String := ["א\"ל", "רב", "אשי", "לרב", "מרי", "לאו", "שאין", "בו", "מעשה", "הוא", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו", "אמר", "ליה", "רבי", "יהודה", "היא", "דאמר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev lashes (action yehudaView : Bool) := action || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 4).take 2 = ["רבי", "ינאי"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["מנין", "למחשב", "בקדשים", "שהוא", "לוקה"]) ∧
    (lashes a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 8 = ["וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (lashes false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.LashesForIntent
