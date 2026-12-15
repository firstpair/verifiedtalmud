import VerifiedTalmud.Catalog
/-! 21b:1. The flags mark that what was sold is a person (not land) and that he was sold to a gentile. The verse makes his redemption an obligation. Rabbi Yehoshua (taken as Rabbi Yehoshua ben Ḥananya, the Tanna) holds that there is no requirement to redeem land; the English explains that a person is different, lest he assimilate among gentiles, so only the person must be redeemed. -/
namespace Talmud.RedeemingTheSlaveEvenForRabbiYehoshua
open Catalog

def words : List String := ["ההוא", "לקובעו", "חובה", "ואפי'", "לרבי", "יהושע"]

abbrev mustRedeem (isPerson soldToGentile : Bool) : Bool := isPerson && soldToGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 1 = ["יהושע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 2 = ["לקובעו", "חובה"]) ∧
    (mustRedeem true true = true ∧ mustRedeem true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 2 = ["לרבי", "יהושע"]) ∧
    (mustRedeem false s = false ∧ mustRedeem true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RedeemingTheSlaveEvenForRabbiYehoshua
