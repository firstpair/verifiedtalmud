import VerifiedTalmud.Catalog
/-! 3:4:2. Use a single completed change of possession by the relevant stage. Annona begins in Jewish possession, and possible collection alone does not count as completion. The opening mishna distinguishes mere entrustment from a gift before rolling. In the entrusted case an effective transfer to the worker is needed, whereas collection of annona transfers it away. -/
namespace Talmud.AnnonaAndEntrustedDough
open Catalog

def words : List String := ["הלכה:", "מָה", "בֵינָהּ", "לְעִיסַּת", "אַרְנוֹנָא.", "שֶׁמָּא", "אֵינָהּ", "חַיֶיבֶת", "בְּחַלָּה.", "תַּמָּן", "בִּרְשׁוּת", "יִשְׂרָאֵל", "הוּא", "שֶׁמָּא", "יִמָּלֵךְ", "הַגּוֹי", "לִיטְּלָהּ.", "בְּרַם", "הָכָא", "לְדַעְתּוֹ", "הִיא", "תְלוּיָה."]

abbrev control1036 (initialJewish transferred : Bool) := initialJewish != transferred

theorem textualCase (t : Bool) :
    ((words.drop 9).take 8 = ["תַּמָּן", "בִּרְשׁוּת", "יִשְׂרָאֵל", "הוּא", "שֶׁמָּא", "יִמָּלֵךְ", "הַגּוֹי", "לִיטְּלָהּ."]) ∧
    (control1036 true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (gift taken : Bool) :
    ((words.drop 1).take 4 = ["מָה", "בֵינָהּ", "לְעִיסַּת", "אַרְנוֹנָא."] ∧
     (words.drop 17).take 5 = ["בְּרַם", "הָכָא", "לְדַעְתּוֹ", "הִיא", "תְלוּיָה."]) ∧
    (control1036 false gift = control1036 true taken ↔ gift ≠ taken) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> cases taken <;> decide

end Talmud.AnnonaAndEntrustedDough
