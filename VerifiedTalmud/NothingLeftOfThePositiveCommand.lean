import VerifiedTalmud.Catalog
/-! 141a:11–12. The first flag selects that view, the second records that the mother bird was slaughtered. Until then he can still send her away. He reads the command to send as applying only at the outset, so once she is taken no positive command is left to be overridden. -/
namespace Talmud.NothingLeftOfThePositiveCommand
open Catalog

def paragraph11 : List String := ["אלא", "למאן", "דתני", "בטלו", "ולא", "בטלו", "כמה", "דלא", "שחטה", "לא", "עבריה", "ללאו"]
def paragraph12 : List String := ["ותו", "לר'", "יהודה", "דאמר", "שלח", "מעיקרא", "משמע", "אפי'", "עשה", "נמי", "ליכא"]

def words : List String := paragraph11 ++ paragraph12
abbrev prohibitionComplete (negatedView slaughtered : Bool) := !negatedView || slaughtered
abbrev positiveRemains (yehuda tookMother : Bool) := !(yehuda && tookMother)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["יהודה", "דאמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["כמה", "דלא", "שחטה", "לא", "עבריה", "ללאו"]) ∧
    (prohibitionComplete true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 7 = ["שלח", "מעיקרא", "משמע", "אפי'", "עשה", "נמי", "ליכא"]) ∧
    (positiveRemains true true = false ∧ positiveRemains false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NothingLeftOfThePositiveCommand
