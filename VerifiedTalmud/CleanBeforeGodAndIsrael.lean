import VerifiedTalmud.Catalog
/-! 3:2:10–11. The flags record a curly head, which Rabbi Yishmael’s teaching bars, and that they speak with him from his entry to his exit. Rabbi Tanḥuma explains why his mouth is not filled with water. Count the Torah, the Prophets and the Writings once each. Gamliel the Twin asks Rabbi Yose son of Rabbi Bun which proof is clearest. -/
namespace Talmud.CleanBeforeGodAndIsrael
open Catalog

def paragraph10 : List String := ["[שֶׁמָּא", "יַעֲנִי", "וְיֹאמְרוּ", "וכו׳.]", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "קִיוֵוץ", "לֹא", "יִתְרוֹם", "מִפְּנֵי", "הַחֲשַׁד.", "תַּנֵּי.", "הַגִּיזְבְּרִין", "הָיוּ", "מְפַסְפְּסִין", "בְּקִילִּקִין.", "תַּנֵּי", "מְדַבְּרִין", "הָיוּ", "עִמּוֹ", "מִשָּׁעָה", "שֶׁהוּא", "נִכְנַס", "עַד", "שָׁעָה", "שֶׁהוּא", "יוֹצֵא.", "וִימַלֵּא", "פּוּמֵיהּ", "מוֹי.", "אָמַר", "רִבִּי", "תַנְחוּמָא.", "מִפְּנֵי", "הַבְּרָכָה."]
def paragraph11 : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹנָתָן.", "בַּתּוֹרָה", "וּבַנְּבִיאים", "וּבַכְּתובִים", "מָצָאנוּ", "שֶׁאָדָם", "צָרִיךְ", "לָצֵאת", "יְדֵי", "הַבִּרְיוֹת", "כְּדֶרֶךְ", "שֶׁהוּא", "צָרִיךְ", "לָצֵאת", "יְדֵי", "הַמָּקוֹם.", "בַּתּוֹרָה", "מְנַיִין.", "דִּכְתִיב", "וִהְיִיתֶם", "נְקִיִים", "מֵיְיָ", "וּמִיִּשְׂרָאֵל.", "בַּנְּבִיאים", "מְנַיִין.", "דִּכְתִיב", "אֵל", "אֱלֹהִים", "יְי", "אֵל", "אֱלֹהִים", "יְי", "הוּא", "יֹוֹדֵעַ", "וְיִשְׂרָאֵל", "הוּא", "יֵדָע.", "בַּכְּתובִים", "מְנַיִין.", "שֶׁנֶּאֱמַר", "וּמְצָא", "חֵן", "וְשֵׂכֶל", "טוֹב", "בְּעֵינֵי", "אֱלֹהִים", "וְאָדָם.", "גַּמְלִיאֵל", "זֵוּגָא", "שָׁאַל", "לְרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אֵי", "זֶהוּ", "הַמְחוּוָר", "שֶׁבְּכוּלָּן.", "אָמַר", "לֵיהּ.", "וִהְיִיתֶם", "נְקִיִים", "מֵיְיָ", "וּמִיִּשְׂרָאֵל."]

def words : List String := paragraph10 ++ paragraph11
abbrev aboveSuspicion (curlyHaired spokenWithThroughout : Bool) := !curlyHaired && spokenWithThroughout

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 31).take 3 = ["אָמַר", "רִבִּי", "תַנְחוּמָא."]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 36).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 40).take 3 = ["בְּשֵׁם", "רִבִּי", "יוֹנָתָן."]) else
  if p = «gamliel-the-twin» then decide ((words.drop 89).take 2 = ["גַּמְלִיאֵל", "זֵוּגָא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 92).take 4 = ["לְרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «gamliel-the-twin» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 7).take 5 = ["קִיוֵוץ", "לֹא", "יִתְרוֹם", "מִפְּנֵי", "הַחֲשַׁד."]) ∧
    (aboveSuspicion c s = true ↔ c = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (torah prophets writings : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «gamliel-the-twin» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 43).take 9 = ["בַּתּוֹרָה", "וּבַנְּבִיאים", "וּבַכְּתובִים", "מָצָאנוּ", "שֶׁאָדָם", "צָרִיךְ", "לָצֵאת", "יְדֵי", "הַבִּרְיוֹת"]) ∧
    (torah = 1 → prophets = 1 → writings = 1 → torah + prophets + writings = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CleanBeforeGodAndIsrael
