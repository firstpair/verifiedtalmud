import VerifiedTalmud.Catalog
/-! 2:12:3. Contrast his prior marriage with her subsequent marriage to someone else. Hold the underlying restriction fixed. The rationale about an uncertain future accompanies her intervening marriage. Compare two distinct ways that a marriage ends. -/
namespace Talmud.TwoDifferentInterveningMarriages
open Catalog

def words : List String := ["וְכוּלָּן", "שֶׁהָיוּ", "לָהֶם", "נָשִׁים", "וָמֵתוּ", "מוּתָּרוֹת", "לְהִינָּשֵׂא", "לָהֶן.", "לֹא", "אָמַר", "אֶלָּא", "מֵתוּ.", "הָא", "אִם", "נִתְגָּרְשׁוּ", "לֹא.", "וְכוּלָּן", "שֶׁנִּשְּׂאוּ", "לַאֲחֵרִים", "וְנִּתְאַלְמְנוּ", "אוּ", "נִתְגָּרְשׁוּ", "מוּתָּרוֹת", "לְהִנָּשֵׂא", "לָהֶן.", "שֶׁאֵין", "אָדָם", "מָצוּי", "לַחֲטוֹא", "לְאַחַר", "זְמָן.", "וְכוּלָּן", "מוּתָּרוֹת", "לִיבְנֵיהֶן", "וְלַאֲחֵיהֶן.", "שֶׁאֵין", "אָדָם", "מָצוּי", "לַחֲטוֹא", "לֹא", "מִפְּנֵי", "בְנוֹ", "וְלֹא", "מִפְּנֵי", "אָחִיו."]

abbrev release2109 (herMarriage death divorce : Bool) := death || (herMarriage && divorce)

theorem textualCase (w d : Bool) :
    ((words.drop 8).take 8 = ["לֹא", "אָמַר", "אֶלָּא", "מֵתוּ.", "הָא", "אִם", "נִתְגָּרְשׁוּ", "לֹא."] ∧
     (words.drop 19).take 6 = ["וְנִּתְאַלְמְנוּ", "אוּ", "נִתְגָּרְשׁוּ", "מוּתָּרוֹת", "לְהִנָּשֵׂא", "לָהֶן."]) ∧
    (release2109 true w d ≠ release2109 false w d ↔ w = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (h : Bool) :
    ((words.drop 25).take 6 = ["שֶׁאֵין", "אָדָם", "מָצוּי", "לַחֲטוֹא", "לְאַחַר", "זְמָן."]) ∧
    (release2109 h true false = release2109 h false true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoDifferentInterveningMarriages
