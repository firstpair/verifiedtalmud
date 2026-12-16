import VerifiedTalmud.Catalog
/-! 8b:15. Rabbi Elazar’s statement continues on 9a. In a case where the claim entails prohibition, the first component records its personal force. The second component tracks separate evidence. Personal credibility in the stated case does not supply testimony against anyone else. -/
namespace Talmud.PersonalEffectOfTheGroomsClaim
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר"]

abbrev effect199 (claim independentEvidence : Bool) := (claim || independentEvidence, independentEvidence)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) ∧
    ((effect199 true e).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) ∧
    (effect199 true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PersonalEffectOfTheGroomsClaim
