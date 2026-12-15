import VerifiedTalmud.Catalog
/-! 7:2:56. The flags mark a large letter and room in its place to write two letters. Erasing such a letter makes one liable; writing one large letter in the same space does not. The flag marks erasing in order to correct. Rabbi Menaḥem son of Rabbi Yose says erasing to correct makes one liable while writing to spoil does not, so on his view the stringency applies when the erasing is to correct. -/
namespace Talmud.ErasingABigLetterIsStricter
open Catalog

def words : List String := ["מָחַק", "אוֹת", "אַחַת", "גְּדוֹלָה", "וְיֵשׁ", "בִּמְקוֹמָהּ", "כְּדֵי", "לִכְתוֹב", "שְׁתֵי", "אוֹתוֹת", "חַיָיב.", "כָּתַב", "אוֹת", "אַחַת", "גְּדוֹלָה", "אַף", "עַל", "פִּי", "שֶׁיֵּשׁ", "בִּמְקוֹמָהּ", "כְּדֵי", "לִכְתוֹב", "שְׁתֵי", "אוֹתִיּוֹת", "פָּטוּר.", "רִבִּי", "מְנַחֵם", "בֵּירִבִּי", "יוֹסֵי", "אוֹמֵר.", "זֶה", "חוֹמֶר", "בְּמוֹחֵק", "מִכּוֹתֵב.", "שֶׁהַמּוֹחֵק", "עַל", "מְנָת", "לְתַקֵּן", "חַיָיב.", "וְהַכּוֹתֵב", "עַל", "מְנָת", "לְקַלְקֵל", "פָּטוּר.", "יֵשׁ", "שֶׁהוּא", "כוֹתֵב", "נְקוּדָה", "אַחַת", "וְחַיָיב", "עָלֶיהָ", "מִשּׁוּם", "כּוֹתֵב", "וּמִשּׁוּם", "מוֹחֵק.", "יֵשׁ", "שֶׁהוּא", "מוֹחֵק", "נְקוּדָה", "אַחַת", "וְחַיָיב", "עָלֶיהָ", "מִשּׁוּם", "כּוֹתֵב", "וּמִשּׁוּם", "מוֹחֵק.", "הֵיךְ", "עֲבִידָא.", "הָיָה", "דַלֶּ״ת", "וַעֲשָׂאוֹ", "רֵישׁ.", "רֵישׁ", "וַעֲשָׂאוֹ", "דַלֶּת.", "חַיָיב", "מִשּׁוּם", "כּוֹתֵב", "וּמִשּׁוּם", "מוֹחֵק."]

abbrev erasingLiable (bigLetter roomForTwo : Bool) : Bool := bigLetter && roomForTwo
abbrev stricter (p : Person) (toCorrect : Bool) : Bool := decide (p = «rabbi-menahem-b-r-yose») && toCorrect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 25).take 4 = ["רִבִּי", "מְנַחֵם", "בֵּירִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 4).take 6 = ["וְיֵשׁ", "בִּמְקוֹמָהּ", "כְּדֵי", "לִכְתוֹב", "שְׁתֵי", "אוֹתוֹת"]) ∧
    (erasingLiable true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 30).take 3 = ["זֶה", "חוֹמֶר", "בְּמוֹחֵק"]) ∧
    (stricter «rabbi-menahem-b-r-yose» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ErasingABigLetterIsStricter
