import VerifiedTalmud.Catalog
/-! 86a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PappaMortgageAnalogy
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "פפא", "מי", "דמי", "גבי", "זבינא", "פסיקא", "מילתייהו", "גבי", "אשה", "מי", "פסיקא", "מילתא", "הא", "לא", "דמי", "אלא", "לאומר", "לחבירו", "שדה", "זו", "שמשכנתי", "לך", "לכשאפדנה", "ממך", "תקדיש", "מי", "לא", "קדשה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem premise :
    witness «rav-pappa» = [2] ∧
    atWords ["גבי", "זבינא", "פסיקא", "מילתייהו"] = [6] ∧
    atWords ["גבי", "אשה", "מי", "פסיקא", "מילתא"] = [10] := by decide

theorem analysis :
    witness «rav-pappa» = [2] ∧
    atWords ["שדה", "זו", "שמשכנתי", "לך"] = [21] ∧
    atWords ["לכשאפדנה", "ממך", "תקדיש"] = [25] := by decide

end Talmud.PappaMortgageAnalogy
