import VerifiedTalmud.Catalog
/-! 78b:13. The first flag selects the view of Rabbi Yehuda HaNasi; the second records that climbing a tree on Shabbat is barred only by rabbinic decree. The first flag selects the view of Rabbi Yehuda, who allows a merger made with something from which benefit is forbidden; false selects the Rabbis. -/
namespace Talmud.TreeAndAsheraAsLadder
open Catalog

def words : List String := ["ר\"נ", "בר", "יצחק", "מתני", "הכי", "אילן", "פלוגתא", "דרבי", "ורבנן", "אשירה", "פלוגתא", "דרבי", "יהודה", "ורבנן:"]

abbrev treeOpening (rabbiView barIsRabbinic : Bool) := rabbiView && barIsRabbinic
abbrev asheraOpening (yehudaView benefitForbidden : Bool) := yehudaView || !benefitForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["בר", "יצחק", "מתני"]) else
  if p = «rabi» then decide ((words.drop 7).take 2 = ["דרבי", "ורבנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (v b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["אילן", "פלוגתא", "דרבי", "ורבנן"]) ∧
    (treeOpening v b = true ↔ v = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["אשירה", "פלוגתא", "דרבי", "יהודה"]) ∧
    (asheraOpening true f = true ∧ (asheraOpening false f = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TreeAndAsheraAsLadder
