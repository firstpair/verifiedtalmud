import VerifiedTalmud.Catalog
/-! 44b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoWaysOfBlessing
open Catalog

def words : List String := ["מר", "זוטרא", "עביד", "כרב", "יצחק", "בר", "אבדימי", "ורב", "שימי", "בר", "אשי", "עביד", "כר'", "יצחק", "וסימנך", "חד", "כתרי", "ותרי", "כחד"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «mar-zutra» then atWords ["מר", "זוטרא"] else
  if p = «rav-shimi-b-ashi» then atWords ["שימי", "בר", "אשי"] else
  if p = «rav-yitzhak-b-avudimi» then atWords ["יצחק", "בר", "אבדימי"] else
  if p = «rabbi-yitzhak» then atWords ["כר'", "יצחק"] else
  []

theorem practice :
    witness «mar-zutra» = [0] ∧
    witness «rav-shimi-b-ashi» = [8] ∧
    witness «rav-yitzhak-b-avudimi» = [4] ∧
    witness «rabbi-yitzhak» = [12] ∧
    atWords ["עביד"] = [2, 11] ∧
    atWords ["עביד", "כרב", "יצחק", "בר", "אבדימי"] = [2] ∧
    atWords ["עביד", "כר'", "יצחק"] = [11] := by decide

theorem mnemonic :
    witness «mar-zutra» = [0] ∧
    witness «rav-shimi-b-ashi» = [8] ∧
    atWords ["וסימנך"] = [14] ∧
    atWords ["חד", "כתרי"] = [15] ∧
    atWords ["ותרי", "כחד"] = [17] := by decide

end Talmud.TwoWaysOfBlessing
