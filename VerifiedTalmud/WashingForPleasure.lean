import VerifiedTalmud.Catalog
/-! 2:7:3–4. The flag records a local custom to wash. A true flag marks washing for pleasure. The case of Shmuel bar Abba’s sores illustrates the permitted kind. -/
namespace Talmud.WashingForPleasure
open Catalog

def paragraph3 : List String := ["רִבִּי", "יוֹסֵי", "בָּעֵי", "אִיילֵּן", "רַבָּנָן.", "רַבָּנָן", "דְּהָכָא", "אוֹ", "רַבָּנָן", "דְּרוֹמַיָּא.", "אִין", "תֵּימַר", "רַבָּנָן", "דְּהָכָא", "נִיחָא.", "אִין", "תֵּימַר", "רַּבָּנָן", "דְּרוֹמַיָּא.", "רַבְרְבַיָיא", "קוֹמוֹי", "וְהוּא", "שָׁאַל", "לִזְעִירַיָיא.", "אִין", "תֵּימַר", "רַבָּנָן", "דְּרוֹמַיָּיא", "אִינּוּן", "שָׁרְיָין", "וְאִינּוּן", "אָסְרִין.", "דְּתַנִּי", "מָקוֹם", "שֶׁנָּהֲגוּ", "לְהַרְחִיץ", "אַחַר", "הַמִּיטָּה", "מַרְחִיצִין", "וּבְדָרוֹם", "מַרְחִיצִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "אָבוּן", "מִי", "שֶׁהוּא", "מַתִּיר", "אֶת", "הָרְחִיצָה", "הַזֹּאת", "עוֹשֶׂה", "אוֹתָהּ", "בַּאֲכִילָה", "וּשְׁתִיָּיה."]
def paragraph4 : List String := ["הֲדָא", "דְתֵימַר", "בִּרְחִיצָה", "שֶׁל", "תַּעֲנוֹג.", "אֲבָל", "בִּרְחִיצָה", "שֶׁאֵינָהּ", "שֶׁל", "תַּעֲנוֹג", "מוּתָּר.", "כַּהֲדָא", "דִשְׁמוּאֵל", "בַּר", "אַבָּא", "עָלוּ", "בוֹ", "חַטָּטִין", "אָתוּן", "שַׁיְילוּן", "לְרִבִּי", "יָסָא", "מַהוּ", "דְיַסְחֵי.", "אָמַר", "לוֹן", "דְּלָא", "יַסְחֵי", "מַיִית", "הוּא.", "אִין", "בָּעֵי", "אֲפִילוּ", "בְתִשְׁעָה", "בְאַב.", "אִין", "בָּעֵי", "אֲפִילוּ", "בְיוֹם", "הַכִּיפּוּרִים."]

def words : List String := paragraph3 ++ paragraph4
abbrev washes (custom : Bool) := custom
abbrev forbidden (pleasure : Bool) := pleasure

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 43).take 4 = ["יוֹסֵי", "בֵּי", "רִבִּי", "אָבוּן"]) else
  if p = «rav-shmuel-b-abba» then decide ((words.drop 69).take 3 = ["דִשְׁמוּאֵל", "בַּר", "אַבָּא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav-shmuel-b-abba» = true ∧
     (words.drop 33).take 6 = ["מָקוֹם", "שֶׁנָּהֲגוּ", "לְהַרְחִיץ", "אַחַר", "הַמִּיטָּה", "מַרְחִיצִין"]) ∧
    (washes c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav-shmuel-b-abba» = true ∧
     (words.drop 62).take 6 = ["אֲבָל", "בִּרְחִיצָה", "שֶׁאֵינָהּ", "שֶׁל", "תַּעֲנוֹג", "מוּתָּר."]) ∧
    (forbidden p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WashingForPleasure
