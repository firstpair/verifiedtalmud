import VerifiedTalmud.Catalog
/-! 5:1:4. Record the original plant and subsequent growth separately. Both acts include growth and only one extends to the original plant. Follow the English reading of the closing question. Compare the extent of each condition only, leaving the legal objection unresolved. -/
namespace Talmud.AbandoningThePlantOrOnlyItsGrowth
open Catalog

def words : List String := ["וְלָאו", "שַׁנְיָיא", "בֵּין", "לְזֶרַע", "בֵּין", "לְהֶבְקֵר", "בֵּין", "לְחוּצָה", "לָאָרֶץ.", "תַּמָּן", "תַּנִּינָן", "לְעוֹלָם", "הוּא", "נוֹתֵן", "מִשּׁוּם", "פֵּיאָה", "וּפָטוּר", "מִן", "הַמַּעְשְׂרוֹת", "עַד", "שֶׁיִּמְרַח.", "וָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "תַּמָּן", "הוּא", "מַבְקִיר", "עַל", "הַכֹּל", "בְּרַם", "הָכָא", "הוּא", "מַבְקִיר", "עַל", "הַגִּידּוּלִין.", "וְהָא", "תַנִּינָן", "חוּץ", "לָאָרֶץ.", "שַׁנְיָיה", "הִיא", "חוּץ", "לָאָרֶץ", "בֵּין", "לְעִיקָּר", "בֵּין", "לְגִידּוּלִין.", "כָּה", "לֹא", "שַׁנְיָיא", "בֵּין", "לְעִיקָּר", "בֵּין", "לְגִידּוּלִים."]

abbrev relinquish1112 (all : Bool) := (all,true)
abbrev abroad1112 := (true,true)

theorem textualCase (a : Bool) :
    ((words.drop 25).take 11 = ["תַּמָּן", "הוּא", "מַבְקִיר", "עַל", "הַכֹּל", "בְּרַם", "הָכָא", "הוּא", "מַבְקִיר", "עַל", "הַגִּידּוּלִין."]) ∧
    ((relinquish1112 a).2 = true ∧ ((relinquish1112 a).1 ≠ (relinquish1112 a).2 ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 40).take 15 = ["שַׁנְיָיה", "הִיא", "חוּץ", "לָאָרֶץ", "בֵּין", "לְעִיקָּר", "בֵּין", "לְגִידּוּלִין.", "כָּה", "לֹא", "שַׁנְיָיא", "בֵּין", "לְעִיקָּר", "בֵּין", "לְגִידּוּלִים."]) ∧
    (abroad1112 = relinquish1112 true ∧ abroad1112 ≠ relinquish1112 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbandoningThePlantOrOnlyItsGrowth
