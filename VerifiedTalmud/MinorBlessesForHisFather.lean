import VerifiedTalmud.Catalog
/-! 3:3:11. The second flag marks a father who repeats the words after him. Rabbi Yose bar Nehorai, cited in the objection, has no catalog entry. Let a and b be the ages named. -/
namespace Talmud.MinorBlessesForHisFather
open Catalog

def words : List String := ["תַּנִּי", "אֲבָל", "אָמְרוּ", "אִשָּׁה", "מְבָרֶכֶת", "לְבַעֲלָהּ", "וְעֶבֶד", "מְבָרֵךְ", "לְרַבּוֹ", "וְקָטָן", "לְאָבִיו.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "נְהוֹרָאִי", "כָּל", "שֶׁאָמְרוּ", "בְקָטָן", "כְּדֵי", "לְחַנְּכוֹ.", "תִּיפְתָּר", "בְּעוֹנֶה", "אַחֲרֵיהֶן", "(אמן).", "כְּיַי", "דְתַנִּינָן", "תַּמָּן", "מִי", "שֶׁהָיָה", "עֶבֶד", "אוֹ", "אִשָּׁה", "אוֹ", "קָטָן", "מַקְרִין", "אוֹתוֹ", "עוֹנֶה", "אַחֲרֵיהֶן", "מַה", "שֶׁהֵן", "אוֹמְרִין", "וּתְהֵא", "לוֹ", "מְאֵירָה.", "אֲבָל", "אָמְרוּ", "תָּבוֹא", "מְאֵירָה", "לְבֶן", "עֶשְׂרִים", "שֶׁצָּרִיךְ", "לְבֶן", "עֶשֶׂר."]

abbrev discharged (reciterObligated repeatsAfter : Bool) := reciterObligated || repeatsAfter

theorem textualCase (r : Bool) :
    ((words.drop 26).take 3 = ["תִּיפְתָּר", "בְּעוֹנֶה", "אַחֲרֵיהֶן"]) ∧
    (discharged false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 52).take 7 = ["תָּבוֹא", "מְאֵירָה", "לְבֶן", "עֶשְׂרִים", "שֶׁצָּרִיךְ", "לְבֶן", "עֶשֶׂר."]) ∧
    (a = 20 → b = 10 → a - b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MinorBlessesForHisFather
