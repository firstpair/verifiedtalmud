import VerifiedTalmud.Catalog
/-! 2:4:1. Group other possible portions into a remainder. The stated obligation for bakers picks out exactly heave of the tithe and ḥallah. Compare the grocer with the two examples expressly introduced as selling by large measure. The result classifies these examples without exhausting all wholesalers. -/
namespace Talmud.BakersGrocersAndBulkSales
open Catalog

def words : List String := ["משנה:", "הַנַּחְתּוֹמִין", "לֹא", "חִיְיבוּ", "אוֹתָן", "חֲכָמִים", "לְהַפְרִישׁ", "אֶלָּא", "כְדֵי", "תְּרוּמַת", "מַעֲשֵׂר", "וְחַלָּה.", "הַחֶנְוָונִין", "אֵינָן", "רְשָָׁאִין", "לִמְכּוֹר", "אֶת", "הַדְּמַאי.", "וְכָל", "הַמְּשׁוּפָּעִין", "בְּמִידָּה", "גַסָּה", "רְשָׁאִין", "לִמְכּוֹר", "אֶת", "הַדְּמַאי.", "וְאֵלּוּ", "הֵן", "הַמְּשׁוּפָּעִין", "בְּמִידָּה", "גַסָּה", "כְּגוֹן", "הַסִּיטוֹנוֹת", "וּמוֹכְרֵי", "תְבוּאָה."]

inductive Portion1040 where
  | titheHeave | hallah | remainder
  deriving DecidableEq
open Portion1040
abbrev required1040 (p : Portion1040) := p ≠ remainder
inductive Seller1040 where
  | grocer | bulkBuyer | grainSeller
  deriving DecidableEq
open Seller1040
abbrev maySell1040 (s : Seller1040) := s ≠ grocer

theorem textualCase (p : Portion1040) :
    ((words.drop 1).take 11 = ["הַנַּחְתּוֹמִין", "לֹא", "חִיְיבוּ", "אוֹתָן", "חֲכָמִים", "לְהַפְרִישׁ", "אֶלָּא", "כְדֵי", "תְּרוּמַת", "מַעֲשֵׂר", "וְחַלָּה."]) ∧
    (required1040 p ↔ p = titheHeave ∨ p = hallah) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Seller1040) :
    ((words.drop 12).take 6 = ["הַחֶנְוָונִין", "אֵינָן", "רְשָָׁאִין", "לִמְכּוֹר", "אֶת", "הַדְּמַאי."] ∧
     (words.drop 31).take 4 = ["כְּגוֹן", "הַסִּיטוֹנוֹת", "וּמוֹכְרֵי", "תְבוּאָה."]) ∧
    (maySell1040 s ↔ s = bulkBuyer ∨ s = grainSeller) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BakersGrocersAndBulkSales
