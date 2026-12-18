import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12:6:1. Only persons present for the response at halitzah. Judges assumed present. -/
namespace Talmud.JudgesAndOnlookers
open Catalog

def answer (t : Option Person) (judge present : Prop) :=
  judge ∨ (t = some «rabbi-yehudah-b-ilai» ∧ present)

def attribution1 : List String := ["משנה:", "מִצְוַת", "חֲלִיצָה", "בָּא", "הוּא", "וִיבִמְתּוֹ", "לְבֵית", "דִּין", "וְהֵן", "נוֹתְנִין", "לוֹ", "אֶת", "עֵצָה", "הֶהָגוּן", "לוֹ", "שֶׁנֶּאֱמַר", "וְקָרְאוּ", "לוֹ", "זִקְנֵי", "עִירוֹ", "וְדִבְּרוּ", "אֵלָיו", "וְהִיא", "אוֹמֶרֶת", "מֵאֵן", "יְבָמִי", "לְהָקִים", "לְאָחִיו", "שֵׁם", "בְּיִשְׂרָאֵל", "לֹא", "אָבָה", "יַבְּמִי.", "וְהוּא", "אוֹמֵר", "לֹא", "חָפַצְתִּי", "לְקַחְתָּהּ.", "בִּלְשׁוֹן", "הַקּוֹדֶשּׁ", "הָיוּ", "אוֹמְרִים.", "וְנִגְּשָׁה", "יְבִמְתּוֹ", "אֵלָיו", "לְעֵינֵי", "הַזְּקֵינִים", "וְחָלְצָה", "נַעֲלוֹ", "מֵעַל", "רַגְלוֹ", "וְיָרְקָה", "לְפָנָיו", "רוֹק", "שֶׁהוּא", "נִרְאֶה", "לַדַּיָינִים.", "וְעָנְתָה", "וְאָמְרָה", "כָּכָה", "יֵעָשֶׂה", "לָאִישּׁ", "אֲשֶּׁר", "לֹא", "יִבְנֶה", "אֶת", "בֵּית", "אָחִיו.", "עַד", "כָּאן", "הָיוּ", "מַקְרִין.", "וּכְשֶׁהוּקְרָא", "רִבִּי", "הוּרקָנוֹס", "תַּחַת", "הָאֵלָה", "בִּכְפַר", "אָבוּס", "וְגָמַר", "אֶת", "כָּל", "הַפָּרָשָׁה", "הוּחְזְקוּ", "לִהְיוֹת", "גּוֹמְרִין", "כָּל", "הַפָּרָשָּׁה", "וְנִקְרָא", "שְׁמוֹ", "בְּיִשְׂרָאֵל", "בֵּית", "חֲלוּץ", "הַנָּעַל.", "מִצְוָה", "בַדַּיָינִים", "וְלֹא", "מִצְוָה", "בַתַּלְמִידִים.", "רַּבִּי", "יוּדָה", "אוֹמֵר", "מִצְוָה", "עַל", "כָּל", "הָעוֹמְדִין", "שָׁם", "לוֹמַר", "חֲלוּץ", "הַנָּעַל", "חֲלוּץ", "הַנָּעַל."]

def participant (p : Person) : Bool :=
  if p = «hyrkanos-kefar-abus» then decide ((attribution1.drop 73).take 2 = ["רִבִּי", "הוּרקָנוֹס"]) else
  false

theorem contrast (j p : Prop) : (participant «hyrkanos-kefar-abus» = true) ∧
    (answer (some «rabbi-yehudah-b-ilai») j p ∧ ¬ answer none j p ↔ p ∧ ¬ j) := by
  refine ⟨by decide, ?_⟩
  simp [answer]
  grind

theorem extendsRule (j p : Prop) : (participant «hyrkanos-kefar-abus» = true) ∧
    (answer none j p → answer (some «rabbi-yehudah-b-ilai») j p) := by
  refine ⟨by decide, ?_⟩
  simp [answer]
  exact Or.inl

end Talmud.JudgesAndOnlookers
