import VerifiedTalmud.Catalog
/-! 4:3:7. Treat the reported sequence as transitions. Hold the last procedure fixed solely to mark the end of the account. The last stage represents the one-in-ten right on the ground in the translation. The narrative does not establish its future success. -/
namespace Talmud.CoinsProduceAndARightInLand
open Catalog

def words : List String := ["בָּרִאשׁוֹנָה", "הָיוּ", "עוֹשִׂין", "כֵּן", "בְּמָעוֹת.", "הָיוּ", "נוֹטְלִין", "אוֹתָן", "וּבוֹרְחִין.", "הִתְקִינוּ", "שֶׁיְּהוּ", "עוֹשִׂין", "בְּפֵירוֹת.", "אַף", "עַל", "פִּי", "כֵן", "הָיוּ", "נוֹטְלִין", "אוֹתָן", "וְאוֹכְלִין", "אוֹתָן.", "הִתְקִינוּ", "שֶׁיְּהֵא", "מְזַכֶּה", "לוֹ", "אֶחָד", "מֵעֲשָׂרָה", "לְקַרְקַע."]

inductive Medium1102 where
  | coins | produce | right
  deriving DecidableEq
open Medium1102
def revise1102 : Medium1102 → Medium1102
  | coins => produce
  | produce => right
  | right => right

theorem textualCase  :
    ((words.drop 0).take 13 = ["בָּרִאשׁוֹנָה", "הָיוּ", "עוֹשִׂין", "כֵּן", "בְּמָעוֹת.", "הָיוּ", "נוֹטְלִין", "אוֹתָן", "וּבוֹרְחִין.", "הִתְקִינוּ", "שֶׁיְּהוּ", "עוֹשִׂין", "בְּפֵירוֹת."]) ∧
    (revise1102 coins ≠ right ∧ revise1102 (revise1102 coins) = right) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Medium1102) :
    ((words.drop 13).take 16 = ["אַף", "עַל", "פִּי", "כֵן", "הָיוּ", "נוֹטְלִין", "אוֹתָן", "וְאוֹכְלִין", "אוֹתָן.", "הִתְקִינוּ", "שֶׁיְּהֵא", "מְזַכֶּה", "לוֹ", "אֶחָד", "מֵעֲשָׂרָה", "לְקַרְקַע."]) ∧
    ((m ≠ right ∧ revise1102 m = right) ↔ m = produce) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CoinsProduceAndARightInLand
