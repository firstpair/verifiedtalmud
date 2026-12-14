import VerifiedTalmud.Catalog
/-! 14b:10. The flags mark ruling by Rabbi Meir’s view and Rabbi Yosei ruling by his own view. Rabbi ruled impure following Rabbi Meir; Rabbi Meir is abbreviated in the Hebrew and not linked. His own; where his own view applies, the ruling is pure whatever is said of Rabbi Meir. -/
namespace Talmud.RabbiRuledByRabbiMeir
open Catalog

def words : List String := ["ואמר", "רבי", "זירא", "כשטימא", "רבי", "כר\"מ", "וכשטיהר", "רבי", "יוסי", "לעצמו", "טיהר"]

abbrev ruledImpure (followsMeir yoseOwnView : Bool) : Bool := followsMeir && !yoseOwnView

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "זירא"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["כשטימא", "רבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 4 = ["וכשטיהר", "רבי", "יוסי", "לעצמו"]) else
  false

theorem textualCase (m y : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["ואמר", "רבי", "זירא", "כשטימא", "רבי"]) ∧
    (ruledImpure true false = true ∧ (ruledImpure m y = true ↔ m = true ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["וכשטיהר", "רבי", "יוסי", "לעצמו", "טיהר"]) ∧
    (ruledImpure m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbiRuledByRabbiMeir
