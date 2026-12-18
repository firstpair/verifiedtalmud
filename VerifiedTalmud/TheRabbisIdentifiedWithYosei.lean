import VerifiedTalmud.Catalog
/-! 46b:7. Take the Gemara’s identification literally, counting the named authority behind the label. Compare Rabbi Yosei alone to one opponent. On the aligned explanation this is why Rabbi Yoḥanan’s explicit decision matters. -/
namespace Talmud.TheRabbisIdentifiedWithYosei
open Catalog

def words : List String := ["מאן", "חכמים", "רבי", "יוסי"]

abbrev plural1369 (authorities : List Person) := 1 < authorities.length
abbrev attributed1369 := [«rabbi-yose-b-chalafta»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["מאן", "חכמים", "רבי", "יוסי"]) ∧
    (attributed1369.length = 1 ∧ ¬ plural1369 attributed1369) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (other : Person) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 3 = ["חכמים", "רבי", "יוסי"]) ∧
    (¬ (1 < attributed1369.length) ∧ 1 < (attributed1369 ++ [other]).length) := by
  refine ⟨by decide, ?_⟩
  simp [attributed1369]

end Talmud.TheRabbisIdentifiedWithYosei
