import VerifiedTalmud.Catalog
/-! 43b:10. The proposal restricts the prohibition to fashioning the figures oneself. Test possession separately from manufacture. Compare the proposed explanation with a broader hypothetical reading. Leave the subsequent discussion open. -/
namespace Talmud.MakingAndPossessingInGamlielsCase
open Catalog

def words : List String := ["שאני", "ר\"ג", "דאחרים", "עשו", "לו"]

abbrev subject := «rabban-gamliel»
abbrev barred (made possessed includePossession : Bool) := made || (possessed && includePossession)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 5 = ["שאני", "ר\"ג", "דאחרים", "עשו", "לו"]) ∧
    (subject = «rabban-gamliel» ∧ barred false p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 3 = ["דאחרים", "עשו", "לו"]) ∧
    (barred m p true ≠ barred m p false ↔ m = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.MakingAndPossessingInGamlielsCase
