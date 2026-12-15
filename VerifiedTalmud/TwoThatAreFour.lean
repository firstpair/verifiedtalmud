import VerifiedTalmud.Catalog
/-! 3a:6–8. The flag says past-tense oaths are counted. “I will eat” and “I will not eat” are two; with “I ate” and “I did not eat” they are four. The flag says carrying in is counted. Carrying out by the poor man and by the householder are two; with carrying in by each they are four. -/
namespace Talmud.TwoThatAreFour
open Catalog

def paragraph6 : List String := ["שבועות", "שתים", "שהן", "ארבע", "שתים", "שאוכל", "ושלא", "אוכל", "שהן", "ארבע", "אכלתי", "ושלא", "אכלתי"]
def paragraph7 : List String := ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע", "שתים", "ידיעת", "טומאת", "קדש", "וידיעת", "טומאת", "מקדש", "שהן", "ארבע", "קדש", "ומקדש:"]
def paragraph8 : List String := ["יציאות", "שבת", "שתים", "שהן", "ארבע", "שתים", "הוצאה", "דעני", "והוצאה", "דבעל", "הבית", "שהן", "ארבע", "הכנסה", "דעני", "והכנסה", "דבעל", "הבית"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev oathKinds (includePast : Bool) : Nat := if includePast then 4 else 2
abbrev carryKinds (includeIn : Bool) : Nat := if includeIn then 4 else 2

theorem textualCase  :
    ((words.drop 0).take 8 = ["שבועות", "שתים", "שהן", "ארבע", "שתים", "שאוכל", "ושלא", "אוכל"]) ∧
    (oathKinds true = 2 * oathKinds false ∧ oathKinds false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["יציאות", "שבת", "שתים", "שהן", "ארבע"]) ∧
    (carryKinds true = 4 ∧ carryKinds true = oathKinds true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoThatAreFour
