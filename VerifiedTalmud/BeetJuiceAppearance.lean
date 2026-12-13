import VerifiedTalmud.Catalog
/-! 144b:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BeetJuiceAppearance
open Catalog

def words : List String := ["אלא", "היינו", "טעמא", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "תרדין", "שסחטן", "ונתנן", "במקוה", "פוסלין", "את", "המקוה", "בשינוי", "מראה", "והא", "לאו", "בני", "סחיטה", "נינהו", "אלא", "מאי", "אית", "לך", "למימר", "כיון", "דאחשבינהו", "הוה", "להו", "משקה", "ה\"נ", "כיון", "דאחשבינהו", "הוה", "להו", "משקה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-chisda» then atWords ["רב", "חסדא"] else
  []

theorem appearance :
    witness «rav-chisda» = [6] ∧
    atWords ["תרדין", "שסחטן"] = [8] ∧
    atWords ["פוסלין", "את", "המקוה", "בשינוי", "מראה"] = [12] := by decide

theorem repetition :
    witness «rav-chisda» = [6] ∧
    atWords ["כיון", "דאחשבינהו", "הוה", "להו", "משקה"] = [27, 33] ∧
    atWords ["ה\"נ"] = [32] := by decide

end Talmud.BeetJuiceAppearance
