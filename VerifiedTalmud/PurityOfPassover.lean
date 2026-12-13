import VerifiedTalmud.Catalog
/-! 71b:13. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PurityOfPassover
open Catalog

def words : List String := ["מתקיף", "לה", "מר", "זוטרא", "ודלמא", "פסח", "הבא", "בטומאה", "היה", "א\"ל", "רב", "אשי", "תניא", "בהדיא", "מלו", "וטבלו", "ועשו", "פסחיהן", "בטהרה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «mar-zutra» then atWords ["מר", "זוטרא"] else
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem premise :
    witness «mar-zutra» = [2] ∧
    witness «rav-ashi» = [10] ∧
    atWords ["ודלמא", "פסח", "הבא", "בטומאה", "היה"] = [4] ∧
    atWords ["תניא", "בהדיא"] = [12] := by decide

theorem analysis :
    witness «rav-ashi» = [10] ∧
    atWords ["מלו", "וטבלו"] = [14] ∧
    atWords ["ועשו", "פסחיהן", "בטהרה"] = [16] := by decide

end Talmud.PurityOfPassover
