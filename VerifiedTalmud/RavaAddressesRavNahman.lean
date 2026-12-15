import VerifiedTalmud.Catalog
/-! 34a:14. The first flag marks that Rava speaks, the second that Rav Naḥman is addressed. The paragraph introduces a challenge from Rava to Rav Naḥman, so both hold. Two: Rava, who speaks, and Rav Naḥman, to whom he speaks; each named party counts one. -/
namespace Talmud.RavaAddressesRavNahman
open Catalog

def words : List String := ["א\"ל", "רבא", "לרב", "נחמן"]

abbrev exchange (speaker addressee : Bool) : Bool := speaker && addressee
abbrev named (speaker addressee : Bool) : Nat := (if speaker then 1 else 0) + (if addressee then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 3 = ["רבא", "לרב", "נחמן"]) ∧
    (exchange s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 3 = ["רבא", "לרב", "נחמן"]) ∧
    (named true true = 2 ∧ named true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAddressesRavNahman
