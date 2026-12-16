import VerifiedTalmud.Catalog
/-! 1:8:1. Count dissolution of vows as one topic and Sabbath, festival offerings and misuse of sancta as three. The middle class has some textual basis despite its many rulings. Count purity and impurity separately as the Hebrew does. Five of the nine named topics form the final group, more than the first two combined. -/
namespace Talmud.FewVersesAndManyRules
open Catalog

def words : List String := ["משנה:", "הֶיתֵּר", "נְדָרִים", "פּוֹרְחִים", "בָּאֲוִיר", "וְאֵין", "לָהֶן", "עַל", "מַה", "שֶּׁיִיסְמֹכוּ.", "הִילְכוֹת", "שַׁבָּת", "חֲגִיגוֹת", "וּמְעִילוֹת", "כַּהֲרָרִים", "תְּלוּיִּם", "בִּסָעֲרָה.", "מִקְרָא", "מְמוּעָט", "וַהֲלָכוֹת", "מְרוּבּוֹת.", "הַדִּינִים", "וְהָעֲבוֹדוֹת", "הַטַּהֲרוֹת", "וְהַטּוּמְאוֹת", "וְהָעֲרָיוֹת", "יֵשׁ", "לָהֶן", "עַל", "מַה", "שֶּׁיִיסְמֹכוּ.", "וְהֵן", "הֵן", "גּוּפֵי", "תּוֹרָה:"]

inductive Support1028 where
  | airborne | thin | supported
  deriving DecidableEq
open Support1028
def groups1028 := [airborne, thin, thin, thin, supported, supported, supported, supported, supported]

theorem textualCase  :
    ((words.drop 1).take 9 = ["הֶיתֵּר", "נְדָרִים", "פּוֹרְחִים", "בָּאֲוִיר", "וְאֵין", "לָהֶן", "עַל", "מַה", "שֶּׁיִיסְמֹכוּ."] ∧
     (words.drop 17).take 4 = ["מִקְרָא", "מְמוּעָט", "וַהֲלָכוֹת", "מְרוּבּוֹת."]) ∧
    ((groups1028.filter (· == airborne)).length = 1 ∧ (groups1028.filter (· == thin)).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 10 = ["הַדִּינִים", "וְהָעֲבוֹדוֹת", "הַטַּהֲרוֹת", "וְהַטּוּמְאוֹת", "וְהָעֲרָיוֹת", "יֵשׁ", "לָהֶן", "עַל", "מַה", "שֶּׁיִיסְמֹכוּ."]) ∧
    ((groups1028.filter (· == supported)).length = 5 ∧ (groups1028.filter (· != supported)).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FewVersesAndManyRules
