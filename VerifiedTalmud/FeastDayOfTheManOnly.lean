import VerifiedTalmud.Catalog
/-! 1:3:1–2. The first flag marks the day of the celebration itself, the second that the trade is with the man who celebrates. It explains the baraita as a case where both were shaved together, so the two celebrations fall on one day and only that day is forbidden. -/
namespace Talmud.FeastDayOfTheManOnly
open Catalog

def paragraph1 : List String := ["משנה:", "יוֹם", "תִּגְלַחַת", "זְקָנוֹ", "וּבְלוֹרִיתוֹ", "יוֹם", "שֶׁעָלָה", "בוֹ", "מִן", "הַיָּם", "וְיוֹם", "שֶׁיָּצָא", "בוֹ", "מִבֵּית", "הָאֲסוּרִים", "וְגוֹי", "שֶׁעָשָׂה", "מִשְׁתֶּה", "לִבְנוֹ", "אֵינוֹ", "אָסוּר", "אֶלָּא", "אוֹתוֹ", "הַיּוֹם", "וְאוֹתוֹ", "הָאִישׁ."]
def paragraph2 : List String := ["הלכה:", "יוֹם", "תִּגְלַחַת", "זְקָנוֹ", "כול׳.", "מַה.", "אוֹתוֹ", "הַיּוֹם", "בִּלְבַד.", "אוֹ", "אוֹתוֹ", "הַיּוֹם", "בְּכָל", "שָׁנָה.", "וְהָתַנֵּי.", "תִּגְלַחְתּוֹ", "וְתִגְלַחַת", "בְּנוֹ", "אֲסוּרָה.", "תִּיפְתָּר", "שֶׁגִּילְּחוּ", "שְׁנֵיהֶן", "כְּאַחַת.", "וְהָתַנֵּי.", "מִשְׁתֵּהוּ", "וּמִשְׁתֶּה", "בְנוֹ", "אֲסוּרָה.", "תִּיפְתָּר", "שֶׁגִּילְּחוּ", "שְׁנֵיהֶן", "כְּאַחַת", "שֶׁנָּשְׂאוּ", "נָשִׁים.", "וְהָתַנֵּי.", "לֵידָתוֹ", "וְלֵידַת", "בְּנוֹ", "אֲסוּרָה.", "אִית", "לָךְ", "מֵימַר.", "שֶׁנּוֹלְדוּ", "שְׁנֵיהֶן", "כְּאַחַת.", "תִּיפְתָּר", "בְּהַהוּא", "דְּלָא", "אַסְפִּיק", "מֵיעֲבַד", "בְּיוֹמֵיהּ", "עַד", "דְּאִיתְיְלִיד", "לֵיהּ", "בַּר", "וַעֲבַד", "כְּחָדָא."]

def words : List String := paragraph1 ++ paragraph2
abbrev forbiddenDay (sameDay sameMan : Bool) := sameDay && sameMan
abbrev forbiddenDays (together : Bool) : Nat := if together then 1 else 2

theorem textualCase (d m : Bool) :
    ((words.drop 19).take 7 = ["אֵינוֹ", "אָסוּר", "אֶלָּא", "אוֹתוֹ", "הַיּוֹם", "וְאוֹתוֹ", "הָאִישׁ."]) ∧
    (forbiddenDay d m = true ↔ (d = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence  :
    ((words.drop 45).take 4 = ["תִּיפְתָּר", "שֶׁגִּילְּחוּ", "שְׁנֵיהֶן", "כְּאַחַת."]) ∧
    (forbiddenDays true = 1 ∧ forbiddenDays false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeastDayOfTheManOnly
