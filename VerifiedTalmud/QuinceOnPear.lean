import VerifiedTalmud.Catalog
/-! 1:4:4. Quince on pear; the flag says whether one follows Beit Shammai’s student. He was of Beit Shammai’s students. -/
namespace Talmud.QuinceOnPear
open Catalog

def words : List String := ["בְּשׁוּקֵי", "שֶׁל", "צִיפּוֹרִין", "הָיוּ", "מַרְכִּיבִין", "קְרוּסְטָמֵלִין", "עַל", "גַּבֵּי", "אֲגַס.", "רָאָם", "תַּלְמִיד", "אֶחָד", "אָמַר", "לָהֶן", "אֲסוּרִים", "אַתֶּם", "הָלְכוּ", "וּקְצָצוּם", "וּבָאוּ", "וְשָׁאֲלוּ", "בְיַבְנֶה", "אָמַר", "לָהֶן", "מִי", "שֶׁפָּגַע", "בָּכֶם", "מִתַּלְמִידֵי", "בֵית", "שַׁמַּאי", "הֲווּ.", "לֹא", "אָמַר", "אֶלָּא", "קְרוּסְטָמֵיל", "עַל", "גַּבֵּי", "אֲגַס.", "הָא", "אֲגַס", "עַל", "גַּבֵּי", "חִיזְרָר", "לֹא."]

abbrev forbidden2979 (shammai : Bool) : Bool := shammai

theorem textualCase  :
    ((words.drop 0).take 9 = ["בְּשׁוּקֵי", "שֶׁל", "צִיפּוֹרִין", "הָיוּ", "מַרְכִּיבִין", "קְרוּסְטָמֵלִין", "עַל", "גַּבֵּי", "אֲגַס."]) ∧
    (forbidden2979 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["מִי", "שֶׁפָּגַע", "בָּכֶם", "מִתַּלְמִידֵי", "בֵית", "שַׁמַּאי", "הֲווּ."]) ∧
    (forbidden2979 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuinceOnPear
