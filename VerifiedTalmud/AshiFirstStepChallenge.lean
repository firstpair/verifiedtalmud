import VerifiedTalmud.Catalog
/-! 4b:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AshiFirstStepChallenge
open Catalog

def words : List String := ["ת\"ל", "ובעלה", "ולמה", "לי", "קרא", "הא", "אתיא", "לה", "אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא", "מהיכא", "קא", "מייתית", "לה", "מיבמה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["אמר", "רב", "אשי"] else
  []

theorem premise :
    witness «rav-ashi» = [8] ∧
    atWords ["ולמה", "לי", "קרא"] = [2] ∧
    atWords ["מעיקרא", "דדינא", "פירכא"] = [14] := by decide

theorem analysis :
    witness «rav-ashi» = [8] ∧
    atWords ["מהיכא", "קא", "מייתית", "לה", "מיבמה"] = [17] := by decide

end Talmud.AshiFirstStepChallenge
