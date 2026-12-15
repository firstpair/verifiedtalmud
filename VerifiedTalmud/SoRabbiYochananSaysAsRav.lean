import VerifiedTalmud.Catalog
/-! 176a:13. If Rabbi Yoḥanan holds this he says what Rav says; both rulings true make them the same. “And so Rabbi Yoḥanan says”: he agrees with Rav exactly when his ruling matches. -/
namespace Talmud.SoRabbiYochananSaysAsRav
open Catalog

def words : List String := ["אי", "הכי", "היינו", "דרב", "אימא", "וכן", "אמר", "רבי", "יוחנן:"]

abbrev sameRuling (rav yochanan : Bool) : Bool := rav == yochanan

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["וכן", "אמר", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אי", "הכי", "היינו", "דרב"]) ∧
    (sameRuling true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["אימא", "וכן", "אמר", "רבי"]) ∧
    (sameRuling true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SoRabbiYochananSaysAsRav
