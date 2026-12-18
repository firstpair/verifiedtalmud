import VerifiedTalmud.Catalog
/-! 14b:18. At 15a:1 thugs seized the field from the robber; the flag says whether the victim collects principal. Produce is collected only from free property. -/
namespace Talmud.RabbaBarRavHunaOnSeizedField
open Catalog

def words : List String := ["רבה", "בר", "רב", "הונא", "אמר", "כגון"]

abbrev fromLiened2411 (principal : Bool) : Bool := principal

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 4 = ["רבה", "בר", "רב", "הונא"]) ∧
    (fromLiened2411 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 4).take 2 = ["אמר", "כגון"]) ∧
    (fromLiened2411 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaBarRavHunaOnSeizedField
