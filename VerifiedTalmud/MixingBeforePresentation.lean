import VerifiedTalmud.Catalog
/-! 9a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MixingBeforePresentation
open Catalog

def words : List String := ["איתמר", "בללה", "חוץ", "לחומת", "עזרה", "ר'", "יוחנן", "אמר", "פסולה", "ר\"ל", "אמר", "כשרה", "ר\"ל", "אמר", "כשרה", "דכתיב", "ויצק", "עליה", "שמן", "ונתן", "עליה", "לבונה", "והדר", "והביאה", "אל", "בני", "אהרן", "הכהנים", "וקמץ"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["יוחנן"] else
  if p = «rabbi-shimon-b-lakish» then atWords ["ר\"ל"] else
  if p = «aaron» then atWords ["אהרן"] else
  []

theorem premise :
    witness «rabbi-yochanan-b-napacha» = [6] ∧
    witness «rabbi-shimon-b-lakish» = [9, 12] ∧
    atWords ["בללה", "חוץ", "לחומת", "עזרה"] = [1] ∧
    atWords ["יוחנן", "אמר", "פסולה"] = [6] ∧
    atWords ["ר\"ל", "אמר", "כשרה"] = [9, 12] := by decide

theorem analysis :
    witness «rabbi-shimon-b-lakish» = [9, 12] ∧
    witness «aaron» = [26] ∧
    atWords ["ויצק", "עליה", "שמן", "ונתן", "עליה", "לבונה"] = [16] ∧
    atWords ["והדר", "והביאה", "אל", "בני", "אהרן", "הכהנים"] = [22] := by decide

end Talmud.MixingBeforePresentation
