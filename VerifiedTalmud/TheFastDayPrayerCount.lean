import VerifiedTalmud.Catalog
/-! 2:2:1–2. Keep the daily eighteen fixed. The total of twenty-four determines the number of additional benedictions uniquely. Follow the translation taking unavailability of a qualified leader to permit a substitute. Only someone outside the preferred qualifications needs that fallback. -/
namespace Talmud.TheFastDayPrayerCount
open Catalog

def paragraph1 : List String := ["משנה:", "עָמְדוּ", "בִתְפִילָּה", "מוֹרִידִין", "לִפְנֵי", "הַתֵּיבָה", "זָקֵן", "וְרָגִיל", "וְיֶשׁ", "לוֹ", "בָנִים", "וּבֵיתוֹ", "רֵיקָן", "כְּדֵי", "שֶׁיְּהֵא", "לִבּוֹ", "שָׁלֵם", "בַּתְּפִילָּה.", "וְאוֹמֵר", "לִפְנֵיהֶן", "עֶשְׂרִים", "וְאַרְבַּע", "בְּרָכוֹת", "שְׁמוֹנֶה", "עֶשְׂרֵה", "שֶׁבְּכָל", "יוֹם", "וּמוֹסִיף", "עֲלֵיהֶן", "עוֹד", "שֵׁשׁ:", "אֵילּוּ", "הֵן.", "זִכְרוֹנוֹת", "וְשׁוֹפָרוֹת.", "אֶל", "ה׳", "בַּצָּרָתָה", "לִּי.", "אֶשָּׂא", "עֵינַי", "אֶל", "הֶהָרִים.", "מִמַּעֲמַקִּים", "קְרָאתִיךָ", "ה׳.", "תְּפִלָּה", "לְעָנִי", "כִי", "יַעֲטֹף."]
def paragraph2 : List String := ["הלכה:", "תַּנֵּי.", "וּשְׁפַל", "בֶּרֶךְ", "וְנוֹחַ", "תִּשְׁחוֹרֶת", "וְרָגִיל", "בְּחָכְמָה", "וְרָגִיל", "בָּאֲגָדָה", "וְיֵשׁ", "לוֹ", "בַיִת", "וְשָׂדֶה.", "תַּנִּינָן", "וּבֵיתוֹ", "רֵיקָן.", "וְאַתְּ", "אָמַר", "הָכֵין.", "יֶשׁ", "לוֹ", "בָנִים", "וּבָנוֹת.", "אִם", "אֵין", "לָהֶן", "מַעֲבִירִין", "כָּל", "מַה", "שֶׁיִּרְצוּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev blessings436 (extra : Nat) := 18 + extra
abbrev choice436 (available meets : Bool) := !available || meets

theorem textualCase (n : Nat) :
    ((words.drop 20).take 11 = ["עֶשְׂרִים", "וְאַרְבַּע", "בְּרָכוֹת", "שְׁמוֹנֶה", "עֶשְׂרֵה", "שֶׁבְּכָל", "יוֹם", "וּמוֹסִיף", "עֲלֵיהֶן", "עוֹד", "שֵׁשׁ:"]) ∧
    (blessings436 n = 24 ↔ n = 6) := by
  refine ⟨by decide, ?_⟩
  unfold blessings436
  omega

theorem consequence (q : Bool) :
    ((words.drop 74).take 7 = ["אִם", "אֵין", "לָהֶן", "מַעֲבִירִין", "כָּל", "מַה", "שֶׁיִּרְצוּ."]) ∧
    (choice436 false q ≠ choice436 true q ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.TheFastDayPrayerCount
