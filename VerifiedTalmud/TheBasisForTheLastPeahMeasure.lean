import VerifiedTalmud.Catalog
/-! 1:3:3. Treat the earlier designation as effective. Partition field area into that lot and the remainder, leaving the rate of assessment unspecified. Assume the first lot is no larger than the field. A positive valid designation prevents counting the whole field a second time. -/
namespace Talmud.TheBasisForTheLastPeahMeasure
open Catalog

def words : List String := ["רִאשׁוֹנָה", "מַהוּ.", "מִן", "מַה", "דְּתַנִּי", "הֲרֵי", "זוּ", "פֵּיאָה", "וְצָרִיךְ", "לִיתֵּן", "בְּסוֹף", "כְּשֵׁיעוּר", "הָדָה", "אָמְרָה", "קִידְּשָׁה", "מִשּׁוּם", "פֵּיאָה.", "מַהוּ", "כְּשֵׁיעוּר", "כָּל", "שָׂדֵהוּ", "אוֹ", "כְשֵׁיעוּר", "הַמִּשְׁתַּיֵיר.", "אֵיפְשַׁר", "לוֹמַר", "קִידְּשָׁה", "מִשּׁוּם", "פֵּיאָה", "וְתֵימַר", "כְּשֵׁיעוּר", "כָּל", "שָׂדֵהוּ", "אֶלָּא", "כְשֵׁיעוּר", "הַמִּשְׁתַּיֵיר."]

abbrev basis1143 (whole first : Nat) := whole - first

theorem textualCase (w f : Nat) :
    ((words.drop 5).take 12 = ["הֲרֵי", "זוּ", "פֵּיאָה", "וְצָרִיךְ", "לִיתֵּן", "בְּסוֹף", "כְּשֵׁיעוּר", "הָדָה", "אָמְרָה", "קִידְּשָׁה", "מִשּׁוּם", "פֵּיאָה."] ∧
     (words.drop 33).take 3 = ["אֶלָּא", "כְשֵׁיעוּר", "הַמִּשְׁתַּיֵיר."]) ∧
    (f ≤ w → f + basis1143 w f = w) := by
  refine ⟨by decide, ?_⟩
  unfold basis1143
  omega

theorem consequence (w f : Nat) :
    ((words.drop 17).take 7 = ["מַהוּ", "כְּשֵׁיעוּר", "כָּל", "שָׂדֵהוּ", "אוֹ", "כְשֵׁיעוּר", "הַמִּשְׁתַּיֵיר."] ∧
     (words.drop 33).take 3 = ["אֶלָּא", "כְשֵׁיעוּר", "הַמִּשְׁתַּיֵיר."]) ∧
    (f ≤ w → (basis1143 w f ≠ w ↔ 0 < f)) := by
  refine ⟨by decide, ?_⟩
  unfold basis1143
  omega

end Talmud.TheBasisForTheLastPeahMeasure
