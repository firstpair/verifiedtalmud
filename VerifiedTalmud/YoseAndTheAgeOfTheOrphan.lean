import VerifiedTalmud.Catalog
/-! 9:7:7. Number claims for damage, debt and settlement from zero. Comparing the three-grade schedule with collection from the least valuable land, the settlement alone already occupies that grade. The discussion distinguishes adult and minor heirs. Under the two schedules compared in Rabbi Yose son of Rabbi Bon’s resolution, only the damage claim spans the full range of two grade steps. The grades are ordinal, not monetary values. -/
namespace Talmud.YoseAndTheAgeOfTheOrphan
open Catalog

def words : List String := ["הַפּוֹגֶמֶת", "כְּתוּבָּתָהּ", "לֹא", "תִפָּרַע", "אֶלָּא", "בִשְׁבוּעָה", "כול.", "אָמַר", "רִבִּי", "יוֹחָָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי.", "אֵין", "פּוֹרְעִין", "מִנִּיכְסֵי", "יְתוֹמִים", "אֶלָּא", "בִשְׁטָר", "שֶׁהָרִיבִּית", "אוֹכֶלֶת", "בּוֹ.", "וְיֵשׁ", "אוֹמְרִים.", "אַף", "לִכְתוּבַּת", "אִשָּׁה.", "אָמַר", "רִבִּי", "יַנַּאי.", "מִפְּנֵי", "מְזוֹנוֹת.", "אָמַר", "רִבִּי", "מַתַּנְיָה.", "מָאן", "חָשׁ", "לִמְזוֹנוֹת.", "רִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "בְּמִגְבָּה", "הַדָּבָר", "תָּלוּי.", "מַאי", "כְדוֹן.", "מִפְּנֵי", "חִינָה.", "מִפְּנֵי", "שֶׁיְּהוּ", "הַכֹּל", "קוֹפְצִין", "עְלֶיהָ", "לִישָּׂאֶנָּה.", "וְיֵשׁ", "אוֹמְרִים.", "אַף", "לִגְזֵילָה", "וְלִנְזִיקִין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אַף", "אֲנָן", "נַמֵּי", "תַנִּינָן", "תַּרְתֵּיהוֹן.", "לִגְזֵילָה", "מִן", "הָדָא.", "אִם", "הָיָה", "דָבָר", "שֶׁיֵּשׁ", "לוֹ", "אַחֵרָיוּת", "חַיָיב", "לְשַׁלֵּם.", "לִנְזִיקִין", "מִן", "הָדָא.", "אֵין", "נִפְרָעִין", "מִנִּיכְסֵי", "יְתוֹמִין", "אֶלָּא", "מִן", "הַזִּיבּוֹרִית.", "כֵּינִי", "מַתְנִיתָא.", "אֵין", "נִפְרָעִין", "מִנִּיכְסֵי", "יְתוֹמִין", "לִנְזִיקִין", "אֶלָּא", "מִן", "הַזִּיבּוֹרִית.", "וְהָא", "תַנֵּי.", "עָמַד", "הַבֶּן", "תַּחַת", "הָאָב", "הַנִיזָּקִין", "שָׁמִין", "בַּעִדִּית", "וּבַעֲלֵי", "הַחוֹב", "בַּבֵּינוֹנִית", "וּכְתוּבַּת", "אִשָּׁה", "בַּזִיבּוֹרִית.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כָּאן", "בְּיָתוֹם", "גָּדוֹל.", "כָּאן", "בְּיָתוֹם", "קָטוֹן."]

def grade (minor : Bool) (claim : Nat) := if minor then 0 else 2 - claim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["רִבִּי", "יוֹחָָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 11).take 2 = ["רִבִּי", "יַנַּאי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 116).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 106).take 9 = ["הַנִיזָּקִין", "שָׁמִין", "בַּעִדִּית", "וּבַעֲלֵי", "הַחוֹב", "בַּבֵּינוֹנִית", "וּכְתוּבַּת", "אִשָּׁה", "בַּזִיבּוֹרִית."] ∧
     (words.drop 120).take 6 = ["כָּאן", "בְּיָתוֹם", "גָּדוֹל.", "כָּאן", "בְּיָתוֹם", "קָטוֹן."]) ∧
    (c ≤ 2 → (grade true c = grade false c ↔ c = 2)) := by
  refine ⟨by decide, ?_⟩
  simp [grade]
  omega

theorem consequence (c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 92).take 8 = ["אֵין", "נִפְרָעִין", "מִנִּיכְסֵי", "יְתוֹמִין", "לִנְזִיקִין", "אֶלָּא", "מִן", "הַזִּיבּוֹרִית."] ∧
     (words.drop 106).take 3 = ["הַנִיזָּקִין", "שָׁמִין", "בַּעִדִּית"]) ∧
    (grade false c = grade true c + 2 ↔ c = 0) := by
  refine ⟨by decide, ?_⟩
  simp [grade]
  omega

end Talmud.YoseAndTheAgeOfTheOrphan
