import VerifiedTalmud.Catalog
/-! 25a:9–10. The flags mark loss of most of the speaking part and loss of the whole tongue. Either suffices. The flags mark castration, loss of the tongue, and Rabbi’s view. Rabbi frees the slave for castration and all the more for the tongue; Ben Azzai only for the tongue. -/
namespace Talmud.CastrationTongueAndBenAzzai
open Catalog

def paragraph9 : List String := ["והתניא", "על", "לשונו", "ועוד", "תניא", "ושניטל", "רוב", "הלשון", "רבי", "אומר", "רוב", "המדבר", "שבלשונו"]
def paragraph10 : List String := ["אלא", "רבי", "אומר", "סירוס", "ולא", "מיבעיא", "לשון", "בן", "עזאי", "אמר", "לשון", "אבל", "סירוס", "לא", "ומאי", "אף", "אקמייתא", "אי", "הכי", "נקדמה", "דבן", "עזאי", "ברישא"]

def words : List String := paragraph9 ++ paragraph10
abbrev tongueLost (speakingPart wholeTongue : Bool) : Bool := speakingPart || wholeTongue
abbrev freesSlave (castration tongue rabbiView : Bool) : Bool := if rabbiView then castration || tongue else tongue

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 3 = ["רבי", "אומר", "רוב"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 20).take 3 = ["בן", "עזאי", "אמר"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 8).take 5 = ["רבי", "אומר", "רוב", "המדבר", "שבלשונו"]) ∧
    (tongueLost s w = false ↔ s = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (c t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 20).take 7 = ["בן", "עזאי", "אמר", "לשון", "אבל", "סירוס", "לא"]) ∧
    (freesSlave c t true = true ↔ c = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.CastrationTongueAndBenAzzai
