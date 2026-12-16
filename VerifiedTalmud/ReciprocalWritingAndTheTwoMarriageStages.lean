import VerifiedTalmud.Catalog
/-! 9:1:3. Read the reciprocal case with the preceding discussion of ineffective language. Initial holdings need not be equal for preservation to be symmetric. Fix the wording covering both stages. The question concerns permission to sell in advance, leaving validity after a sale open. -/
namespace Talmud.ReciprocalWritingAndTheTwoMarriageStages
open Catalog

def words : List String := ["כָּתַב", "לָהּ", "וְכָתַבְתָּהּ", "לוֹ.", "כְּשֵׁם", "שֶׁאֵינוֹ", "מְאַבֵּד", "זְכוּתוֹ", "כָּךְ", "אִשָּׁה", "אֵינָהּ", "מְאַבֶּדֶת", "זְכוּתָהּ.", "כָּתַב", "לָהּ", "מִן", "הָאֵירוּסִין", "וּמִן", "הַנִּישּׂוּאִין.", "פְּלוּגְתָא", "דְּבֵית", "שַׁמַּי", "וּבֵית", "הִלֵּל.", "עַל", "דַּעְתּוֹן", "דְּבֵית", "שַׁמַּי", "תִּמְכּוֹר.", "עַל", "דַּעְתּוֹן", "דְּבֵית", "הִלֵּל", "לֹא", "תִמְכּוֹר."]

abbrev retained1075 (his hers : Bool) := (his, hers)
abbrev sell1075 (shammai : Bool) := shammai

theorem textualCase (h w : Bool) :
    ((words.drop 0).take 13 = ["כָּתַב", "לָהּ", "וְכָתַבְתָּהּ", "לוֹ.", "כְּשֵׁם", "שֶׁאֵינוֹ", "מְאַבֵּד", "זְכוּתוֹ", "כָּךְ", "אִשָּׁה", "אֵינָהּ", "מְאַבֶּדֶת", "זְכוּתָהּ."]) ∧
    ((retained1075 h w).1 = (retained1075 w h).2 ∧ (retained1075 h w).2 = w) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (recommendation : Bool) :
    ((words.drop 13).take 11 = ["כָּתַב", "לָהּ", "מִן", "הָאֵירוּסִין", "וּמִן", "הַנִּישּׂוּאִין.", "פְּלוּגְתָא", "דְּבֵית", "שַׁמַּי", "וּבֵית", "הִלֵּל."] ∧
     (words.drop 24).take 11 = ["עַל", "דַּעְתּוֹן", "דְּבֵית", "שַׁמַּי", "תִּמְכּוֹר.", "עַל", "דַּעְתּוֹן", "דְּבֵית", "הִלֵּל", "לֹא", "תִמְכּוֹר."]) ∧
    ((sell1075 true = recommendation ↔ sell1075 false ≠ recommendation)) := by
  refine ⟨by decide, ?_⟩
  cases recommendation <;> decide

end Talmud.ReciprocalWritingAndTheTwoMarriageStages
