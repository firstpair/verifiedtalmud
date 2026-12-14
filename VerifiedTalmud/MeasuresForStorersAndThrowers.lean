import VerifiedTalmud.Catalog
/-! 8:1:17. The first flag marks one who stores the item, the second following Rabbi Shimon (taken as Rabbi Shimon bar Yoḥai). For one who stores, any amount makes him liable. For the Rabbis the measures are for those who store; even one who stores needs the measure. Rebbi Mana, who comments, is not modeled because the catalog has two entries for him. -/
namespace Talmud.MeasuresForStorersAndThrowers
open Catalog

def words : List String := ["לֹא", "נֱאֶמְרוּ", "כָּל", "הַשִּׁיעוּרִין", "הָאֵילּוּ", "אֶלָּא", "לְמַצְנִיעֵיהֶן.", "אָמַר", "רִבִּי", "מָנָא.", "לְמַצְנִיעֵיהֶן", "כָּל", "שֶׁהֵן.", "וְתַנֵּי", "כֵן", "עַל", "דְּרִבִּי", "שִׁמְעוֹן.", "לֹא", "נֶאֶמְרוּ", "כָּל", "הַשִּׁיעוּרִין", "הָאֵילּוּ", "אֶלָּא", "לְמוֹצִיאֵיהֶן.", "הָא", "לְמַצְנִיעֵיהֶן", "כָּל", "שֶׁהֵן.", "וְתַנֵּי", "כֵן", "עַל", "דְּרַבָּנִן.", "לֹא", "נֱאֶמְרוּ", "כָּל", "הַשִּׁיעוּרִין", "הָאֵילּוּ", "אֶלָּא", "לְמַצְנִיעֵיהֶן.", "הָא", "לְמוֹצִיאָן", "בִּרְבִיעִית."]

abbrev anyAmount (storer followsShimon : Bool) := storer && followsShimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 3 = ["עַל", "דְּרִבִּי", "שִׁמְעוֹן."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 7 = ["לֹא", "נֶאֶמְרוּ", "כָּל", "הַשִּׁיעוּרִין", "הָאֵילּוּ", "אֶלָּא", "לְמוֹצִיאֵיהֶן."]) ∧
    (anyAmount true true = true ∧ anyAmount false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 4 = ["וְתַנֵּי", "כֵן", "עַל", "דְּרַבָּנִן."]) ∧
    (anyAmount s false = false ∧ (anyAmount s f = true ↔ (s = true ∧ f = true))) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.MeasuresForStorersAndThrowers
