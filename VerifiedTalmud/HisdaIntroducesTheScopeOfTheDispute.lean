import VerifiedTalmud.Catalog
/-! 89b:22. Only the attribution appears before the turn. Assume Sanhedrin 90a:1–2. Both forms are disputed for idolatry. For other commandments some true denotes agreed liability and some false exemption. -/
namespace Talmud.HisdaIntroducesTheScopeOfTheDispute
open Catalog

def words : List String := ["אמר", "רב", "חסדא"]

abbrev speaker := «rav-chisda»
abbrev consensus (idolatry full : Bool) : Option Bool := if idolatry then none else some full

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) ∧
    (speaker = «rav-chisda» ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) ∧
    ((consensus i true = consensus i false ↔ i = true) ∧ (consensus i f = none ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

end Talmud.HisdaIntroducesTheScopeOfTheDispute
