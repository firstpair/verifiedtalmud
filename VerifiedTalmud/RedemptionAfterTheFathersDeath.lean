import VerifiedTalmud.Catalog
/-! 4:9:1. Within the stated sale of the family, the rule distinguishes the children from the seller. Only the former gain redemption under the later condition. In the separate land case track the original sale and subsequent purchase. The beneficiary of the transfer who brings the first fruits is the purchaser, without a condition concerning the original owner’s death. -/
namespace Talmud.RedemptionAfterTheFathersDeath
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "אֶת", "עַצְמוֹ", "וְאֶת", "בָּנָיו", "לַגּוֹיִם", "אֵין", "פּוֹדִין", "אוֹתוֹ", "אֲבָל", "פּוֹדִין", "אֶת", "הַבָּנִים", "לְאַחַר", "מִיתַת", "אֲבִיהֶן.", "הַמּוֹכֵר", "אֶת", "שָׂדֵהוּ", "לַגּוֹי", "וְחָזַר", "וּלְקָחָהּ", "מִמֶּנּוּ", "יִשְׂרָאֵל", "הַלּוֹקֵחַ", "מֵבִיא", "בִּיכּוּרִים", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם."]

abbrev redeem1053 (child fatherDead : Bool) := child && fatherDead
abbrev fruits1053 (soldToGentile jewishRepurchase : Bool) := soldToGentile && jewishRepurchase

theorem textualCase (c : Bool) :
    ((words.drop 7).take 10 = ["אֵין", "פּוֹדִין", "אוֹתוֹ", "אֲבָל", "פּוֹדִין", "אֶת", "הַבָּנִים", "לְאַחַר", "מִיתַת", "אֲבִיהֶן."]) ∧
    (redeem1053 c true ≠ redeem1053 c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 17).take 14 = ["הַמּוֹכֵר", "אֶת", "שָׂדֵהוּ", "לַגּוֹי", "וְחָזַר", "וּלְקָחָהּ", "מִמֶּנּוּ", "יִשְׂרָאֵל", "הַלּוֹקֵחַ", "מֵבִיא", "בִּיכּוּרִים", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם."]) ∧
    (fruits1053 s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.RedemptionAfterTheFathersDeath
