import VerifiedTalmud.Catalog
/-! 7:3:3. Compare the two stated reasons by recording which operation each explicitly bars in Jerusalem. A false entry means the operation was not named by that wording. In each reading classify the proposed charge as the operation named by that reason. The place condition then has the same effect for both readings. No general equivalence of sale and redemption follows. -/
namespace Talmud.RedemptionAndChargingTheCompany
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא.", "אֵין", "פּוֹדִין", "מַעֲשֵׂר", "שֵׁינִי", "בִירוּשָׁלֵם."]
def context7s3p1 : List String := ["משנה:", "סָכוֹ", "בְשֶׁמֶן", "שֶׁל", "תְּרוּמָה", "אִם", "חֲבוּרַת", "כֹּהֲנִים", "יֹאכֵלוּ.", "אִם", "שֶׁל", "יִשְׂרָאֵל", "אִם", "חַי", "יְדִיחֶנּוּ.", "וְאִם", "צָלִי", "יִקְלוֹף", "אֶת", "הַחִיצוֹן.", "סָכוֹ", "בְשֶׁמֶן", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "לֹא", "יַעֲשֶׂנּוּ", "דָמִים", "עַל", "בְּנֵי", "חֲבוּרָה", "שֶׁאֵין", "מוֹכְרִין", "מַעֲשֵׂר", "שֵׁנִי", "בִירוּשָׁלֵם:"]


inductive Transaction where
  | sale | redemption
  deriving DecidableEq
def blocked (reading act : Transaction) (jerusalem : Bool) := jerusalem && decide (reading = act)
def charge (reading : Transaction) (here : Bool) := blocked reading reading here

theorem wordingCorrection (t : Transaction) (j : Bool) :
    ((context7s3p1.drop 20).take 16 = ["סָכוֹ", "בְשֶׁמֶן", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "לֹא", "יַעֲשֶׂנּוּ", "דָמִים", "עַל", "בְּנֵי", "חֲבוּרָה", "שֶׁאֵין", "מוֹכְרִין", "מַעֲשֵׂר", "שֵׁנִי", "בִירוּשָׁלֵם:"] ∧
     (words.drop 0).take 7 = ["כֵּינִי", "מַתְנִיתָא.", "אֵין", "פּוֹדִין", "מַעֲשֵׂר", "שֵׁינִי", "בִירוּשָׁלֵם."]) ∧
    (blocked .sale t j ≠ blocked .redemption t j ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases j <;> decide

theorem sameCharge (h : Bool) :
    ((context7s3p1.drop 20).take 16 = ["סָכוֹ", "בְשֶׁמֶן", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "לֹא", "יַעֲשֶׂנּוּ", "דָמִים", "עַל", "בְּנֵי", "חֲבוּרָה", "שֶׁאֵין", "מוֹכְרִין", "מַעֲשֵׂר", "שֵׁנִי", "בִירוּשָׁלֵם:"] ∧
     (words.drop 2).take 5 = ["אֵין", "פּוֹדִין", "מַעֲשֵׂר", "שֵׁינִי", "בִירוּשָׁלֵם."]) ∧
    (charge .sale h = charge .redemption h ∧ charge .redemption true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RedemptionAndChargingTheCompany
