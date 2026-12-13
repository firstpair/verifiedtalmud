import VerifiedTalmud.Catalog
/-! 20b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.VoiceAtDawn
open Catalog

def words : List String := ["מאי", "קריאת", "הגבר", "רב", "אמר", "קרא", "גברא", "רבי", "שילא", "אמר", "קרא", "תרנגולא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["רב", "אמר"] else
  if p = «rabbi-sheila» then atWords ["רבי", "שילא"] else
  []

theorem premise :
    witness «rav» = [3] ∧
    witness «rabbi-sheila» = [7] ∧
    atWords ["קריאת", "הגבר"] = [1] ∧
    atWords ["קרא"] = [5, 10] := by decide

theorem analysis :
    witness «rav» = [3] ∧
    witness «rabbi-sheila» = [7] ∧
    atWords ["רב", "אמר", "קרא", "גברא"] = [3] ∧
    atWords ["רבי", "שילא", "אמר", "קרא", "תרנגולא"] = [7] := by decide

end Talmud.VoiceAtDawn
