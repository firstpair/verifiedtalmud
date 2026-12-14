import VerifiedTalmud.Catalog
/-! 2:1:16. He complains that the Babylonian did not greet him and did not cite a teaching in his name. All know that Rabbi Meir was the student of Rabbi Akiva, and likewise that Rabbi Elazar is the student of Rabbi Yoḥanan. -/
namespace Talmud.ElazarHidesFromYohanan
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "הֲוָה", "מִיסְתַּמֵּיךְ", "עַל", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִּי", "וְהָיָה", "רִבִּי", "אֶלְעָזָר", "חָמֵי", "לֵיהּ", "וּמִיטָּמָר", "מִן", "קֳדָמוֹי.", "אָמַר", "הָא", "תַרְתֵּיי", "מִילִּין", "הָדֵין", "בַּבְלָיָיא", "עֲבִיד", "בִּי", "חָדָא", "דְלָא", "שָׁאֵל", "בִשְׁלוֹמִי.", "וְחָדָא", "דְלֹא", "אָמַר", "שְׁמוּעָתָא", "מִשְּׁמִי.", "אָמַר", "לֵיהּ", "כַּךְ", "אִינּוּן", "נְהִגִין", "גַּבֵּיהֶן.", "זְעִירָא", "לֹא", "שָׁאַל", "בִּשְׁלָמֵיהּ", "דְּרַבָּה", "דְאִינּוּן", "מְקַיְימִין", "רָאוּנִי", "נְעָרִים", "וְנֶחְבָּאוּ.", "מִי", "מְהַלְּכִין", "חָמֵי", "לֵיהּ", "חַד", "בֵּית", "הַמִּדְרָשׁ.", "אָמַר", "לֵיהּ", "הָכָא", "הֲוָה", "רִבִּי", "מֵאִיר", "יָתִיב", "דָּרַשׁ", "וְאָמַר", "שְׁמוּעָתָא", "מִן", "שְׁמֵיהּ", "דְּרִבִּי", "יִשְׁמָעֵאל", "וְלֹא", "אָמַר", "שְׁמוּעָתָא", "מִן", "שְׁמֵיהּ", "דְּרִבִּי", "עֲקִיבָה.", "אָמַר", "לֵיהּ", "כָּל", "עָלְמָא", "יָדְעִין", "דְּרִבִּי", "מֵאִיר", "תַּלְמִידוֹ", "דְרִבִּי", "עֲקִיבָה.", "אָמַר", "לוֹ", "כָּל", "עָלְמָא", "יָדְעִין", "דְּרִבִּי", "אֶלְעָזָר", "תַּלְמִידֵיהּ", "דְרִבִּי", "יוֹחָנָן.", "מִיהוּ", "מִיעֲבוֹר", "קוֹמֵי", "אַהֲדוּרֵי", "צִילְמָיה.", "אָמַר", "לֵיהּ", "מַה", "אִיתְפַּלֵּיג", "לֵיהּ", "אִיקָר.", "אֶלָּא", "עֲבוֹר", "קוֹמוֹי", "וְסַמִּי", "עֵינֵיהּ.", "אָמַר", "לֵיהּ", "רִבִּי", "אֶלְעָזָר", "יְאוּת", "עָבַד", "דְּלָא", "עָבַר", "קוֹמֵיךְ.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "יוֹדֵעַ", "אַתְּ", "לְפַיֵּיס."]

abbrev teacherOf (p : Person) : Option Person := if p = «rabbi-meir» then some «rabbi-akiva» else if p = «rabbi-elazar-b-pedat» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹחָנָן", "הֲוָה"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 6).take 4 = ["יַעֲקֹב", "בַּר", "אִידִּי", "וְהָיָה"]) else
  if p = «rabbi-meir» then decide ((words.drop 61).take 3 = ["רִבִּי", "מֵאִיר", "יָתִיב"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 69).take 2 = ["דְּרִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 85).take 3 = ["תַּלְמִידוֹ", "דְרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 93).take 3 = ["דְּרִבִּי", "אֶלְעָזָר", "תַּלְמִידֵיהּ"]) else
  false

theorem textualCase (greeting citation : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 18).take 3 = ["הָא", "תַרְתֵּיי", "מִילִּין"]) ∧
    (greeting = 1 → citation = 1 → greeting + citation = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 80).take 5 = ["כָּל", "עָלְמָא", "יָדְעִין", "דְּרִבִּי", "מֵאִיר"]) ∧
    (teacherOf «rabbi-meir» = some «rabbi-akiva» ∧ teacherOf «rabbi-elazar-b-pedat» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarHidesFromYohanan
