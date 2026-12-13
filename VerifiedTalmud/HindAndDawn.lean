import VerifiedTalmud.Catalog
/-! 29a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HindAndDawn
open Catalog

def words : List String := ["א\"ר", "אבהו", "מ\"ט", "דרבי", "דכתיב", "(תהלים", "כב,", "א)", "למנצח", "על", "אילת", "השחר", "מה", "אילה", "זו", "קרניה", "מפצילות", "לכאן", "ולכאן", "אף", "שחר", "זה", "מפציע", "לכאן", "ולכאן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-abahu» then atWords ["א\"ר", "אבהו"] else
  if p = «rabi» then atWords ["דרבי"] else
  []

theorem premise :
    witness «rabbi-abahu» = [0] ∧
    witness «rabi» = [3] ∧
    atWords ["מ\"ט", "דרבי"] = [2] ∧
    atWords ["למנצח", "על", "אילת", "השחר"] = [8] := by decide

theorem analysis :
    witness «rabbi-abahu» = [0] ∧
    witness «rabi» = [3] ∧
    atWords ["קרניה", "מפצילות"] = [15] ∧
    atWords ["אף", "שחר", "זה", "מפציע"] = [19] ∧
    atWords ["לכאן", "ולכאן"] = [17, 23] := by decide

end Talmud.HindAndDawn
