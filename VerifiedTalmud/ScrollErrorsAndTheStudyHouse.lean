import VerifiedTalmud.Catalog
/-! 16:1:2. Restrict the comparison to two through four errors per page. Four is the first excluded count in that range. In the three-error case assume correction. The objection about neglecting study can independently block reading. This test does not decide rescue from fire. -/
namespace Talmud.ScrollErrorsAndTheStudyHouse
open Catalog

def words : List String := ["הלכה:", "כָּל", "כִּתְבֵי", "הַקּוֹדֶשׁ", "כול׳.", "מָהוּ", "בֵּין", "שֶׁקּוֹרִין", "בָּהֶן", "בֵּין", "שֶׁאֵין", "קוֹרִין", "בָּהֶן.", "בֵּין", "שֶׁיֵּשׁ", "בָּהֶן", "טָעִיּוֹת.", "בֵּין", "שֶׁאֵין", "בָּהֶן", "טָעִיּוֹת.", "וְהָא", "תַנֵּי.", "סֵפֶר", "שֶׁיֵּשׁ", "בּוֹ", "שְׁתַּיִם", "שָׁלֹשׁ", "טָעִיּוֹת", "בְּכָל", "דַּף", "וָדַף", "מְתַקְּנוֹ", "וְקוֹרֵא", "בוֹ.", "אַרְבַּע", "אֵינוֹ", "קוֹרֵא", "בוֹ.", "מִן", "מַה", "דְתַנִּינָן.", "מִפְּנֵי", "מָה", "אֵין", "קוֹרִין", "בָּהֶן.", "מִפְּנֵי", "בִיטּוּל", "בֵּית", "הַמִּדְרָשׁ.", "הָדָא", "אָמְרָה.", "בֵּין", "תּוֹרָה", "לִנְבִיאִים.", "לְכִתְבֵי", "הַקּוֹדֶשׁ."]

abbrev correct427 (n : Nat) := 2 ≤ n ∧ n ≤ 3
abbrev readable427 (n : Nat) (studyConflict : Bool) := correct427 n ∧ studyConflict = false

theorem textualCase (n : Nat) :
    ((words.drop 23).take 16 = ["סֵפֶר", "שֶׁיֵּשׁ", "בּוֹ", "שְׁתַּיִם", "שָׁלֹשׁ", "טָעִיּוֹת", "בְּכָל", "דַּף", "וָדַף", "מְתַקְּנוֹ", "וְקוֹרֵא", "בוֹ.", "אַרְבַּע", "אֵינוֹ", "קוֹרֵא", "בוֹ."]) ∧
    (2 ≤ n → n ≤ 4 → (correct427 n ↔ n ≠ 4)) := by
  refine ⟨by decide, ?_⟩
  unfold correct427
  omega

theorem consequence (s : Bool) :
    ((words.drop 47).take 4 = ["מִפְּנֵי", "בִיטּוּל", "בֵּית", "הַמִּדְרָשׁ."]) ∧
    (readable427 3 s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScrollErrorsAndTheStudyHouse
