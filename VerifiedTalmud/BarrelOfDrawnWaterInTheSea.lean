import VerifiedTalmud.Catalog
/-! 4a:8–9. Three log of drawn water may stay together in the still sea, but not in a flowing river. It becomes impure from the wine; the first flag marks the wine still there. -/
namespace Talmud.BarrelOfDrawnWaterInTheSea
open Catalog

def paragraph8 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "חבית", "מליאה", "מים", "שנפלה", "לים", "הגדול", "הטובל", "שם", "לא", "עלתה", "לו", "טבילה", "חיישינן", "לשלשה", "לוגין", "שלא", "יהו", "במקום", "אחד", "ודוקא", "לים", "הגדול", "דקאי", "וקיימא", "אבל", "נהרא", "בעלמא", "לא"]
def paragraph9 : List String := ["תניא", "נמי", "הכי", "חבית", "מליאה", "יין", "שנפלה", "לים", "הגדול", "הטובל", "שם", "לא", "עלתה", "לו", "טבילה", "חיישינן", "לשלשה", "לוגין", "שאובין", "שלא", "יהו", "במקום", "אחד", "וכן", "ככר", "של", "תרומה", "שנפל", "שם", "טמא"]

def words : List String := paragraph8 ++ paragraph9
abbrev invalidImmersion (drawnLog : Nat) (stagnant : Bool) : Bool := stagnant && decide (3 ≤ drawnLog)
abbrev loafImpure (wineThere fellThere : Bool) := wineThere && fellThere

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "חבית"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 7 = ["חיישינן", "לשלשה", "לוגין", "שלא", "יהו", "במקום", "אחד"]) ∧
    (invalidImmersion 3 true = true ∧ invalidImmersion 3 false = false ∧ invalidImmersion 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 56).take 7 = ["וכן", "ככר", "של", "תרומה", "שנפל", "שם", "טמא"]) ∧
    (loafImpure true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BarrelOfDrawnWaterInTheSea
