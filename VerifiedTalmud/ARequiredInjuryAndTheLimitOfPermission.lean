import VerifiedTalmud.Catalog
/-! 11:1:1, 11:1:2. Use the later alternatives for wounding in Sabbath and damages law. Hold the parent relationship fixed, assume other conditions, and exclude the separate verbal offense which has a different rule after death. Represent the cited verse’s forty as the explicit upper bound for this argument alone. Under the passage’s premise that the unauthorized case permits none, all positive counts exceed its bound. -/
namespace Talmud.ARequiredInjuryAndTheLimitOfPermission
open Catalog

def paragraph1 : List String := ["משנה:", "וְאֵילּוּ", "הֵן", "הַנֶּחֱנָקִין", "הַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "וְגוֹנֵב", "נֶפֶשׁ", "מִיִּשְׂרָאֵל", "וְזָקֵן", "מַמְרֵא", "עַל", "פִּי", "בֵית", "דִּין", "וּנְבִיא", "הַשֶּׁקֶר", "וְהַמִּתְנַבֵּא", "בְּשֵׁם", "עֲבוֹדָה", "זָרָה", "וְהַבָּא", "עַל", "אֵשֶׁת", "אִישׁ", "וְזוֹמְמֵי", "בַת", "כֹּהֵן", "וּבוֹעֲלָהּ.", "הַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיַּעֲשֶׂה", "בָהֶן", "חַבּוּרָה.", "זֶה", "חוֹמֶר", "בַּמְקַלֵּל", "מִבַּמַּכֶּה", "שֶׁהַמְקַלֵּל", "לְאַחַר", "מִיתָה", "חַיָיב", "וְהַמַּכֶּה", "לְאַחַר", "מִיתָה", "פָּטוּר."]
def paragraph2 : List String := ["הלכה:", "וְאֵילּוּ", "הֵן", "הַנֶּחֱנָקִין", "כול׳.", "אַזְהָרָה", "לַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "מְנַיִין.", "אַרְבָּעִים", "יַכֶּנּוּ", "לֹא", "יוֹסִיף.", "מָה", "אִם", "מִי", "שֶׁהוּא", "מְצוּוֶּה", "לְהַכּוֹת", "הֲרֵי", "הוּא", "מְצוּוֶּה", "שֶׁלֹּא", "לְהַכּוֹת.", "מִי", "שֶׁאֵינוֹ", "מְצֻוֶּה", "לְהַכּוֹת", "אֵינוֹ", "דִין", "שֶׁיְּהֵא", "מְצוּוֶּה", "שֶׁלֹּא", "לְהַכּוּת."]
def context11s1p3 : List String := ["אֵינוֹ", "חַיָיב", "עַד", "שֶׁיַּעֲשֶׂה", "בָהֶן", "חַבּוּרָה.", "כְּאֵי", "זוֹ", "חַבּוּרָה.", "כְּחַבּוּרַת", "שַׁבָּת", "כְּחַבּוּרַת", "נְזָקִין.", "אִין", "תֵּימַר", "כְּחַבּוּרַת", "שַׁבָּת.", "אֲפִילוּ", "לֹא", "חִיסֵּר.", "וְאִין", "תֵּימַר", "כְּחַבּוּרַת", "נְזָקִין.", "עַד", "שָׁעָה", "שֶׁיְּחַסֵּר."]
def words : List String := paragraph1 ++ paragraph2

def injury (alive wound loss strict : Bool) :=
  alive && wound && (!strict || loss)
def limit (permitted : Bool) : Nat := if permitted then 40 else 0

theorem twoReadingsOfInjury (a w l : Bool) :
    ((context11s1p3.drop 9).take 4 = ["כְּחַבּוּרַת", "שַׁבָּת", "כְּחַבּוּרַת", "נְזָקִין."] ∧
     (context11s1p3.drop 17).take 3 = ["אֲפִילוּ", "לֹא", "חִיסֵּר."] ∧
     (context11s1p3.drop 24).take 3 = ["עַד", "שָׁעָה", "שֶׁיְּחַסֵּר."] ∧
     (words.drop 30).take 9 = ["הַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיַּעֲשֶׂה", "בָהֶן", "חַבּוּרָה."] ∧
     (words.drop 43).take 8 = ["שֶׁהַמְקַלֵּל", "לְאַחַר", "מִיתָה", "חַיָיב", "וְהַמַּכֶּה", "לְאַחַר", "מִיתָה", "פָּטוּר."]) ∧
    (injury a w l false ≠ injury a w l true ↔ a = true ∧ w = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> cases l <;> decide

theorem boundedAuthority (n : Nat) :
    ((words.drop 61).take 4 = ["אַרְבָּעִים", "יַכֶּנּוּ", "לֹא", "יוֹסִיף."] ∧
     (words.drop 76).take 10 = ["מִי", "שֶׁאֵינוֹ", "מְצֻוֶּה", "לְהַכּוֹת", "אֵינוֹ", "דִין", "שֶׁיְּהֵא", "מְצוּוֶּה", "שֶׁלֹּא", "לְהַכּוּת."]) ∧
    ((limit false < n ↔ 0 < n) ∧ (limit true < n → limit false < n)) := by
  refine ⟨by decide, ?_⟩
  simp [limit] <;> omega

end Talmud.ARequiredInjuryAndTheLimitOfPermission
