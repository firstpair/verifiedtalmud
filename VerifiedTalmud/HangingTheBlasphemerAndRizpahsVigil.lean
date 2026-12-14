import VerifiedTalmud.Catalog
/-! 6:7:1–2. The first flag marks that he was hanged, the second that he was taken down at once. Leaving him overnight transgresses “do not leave his corpse”. Rebbi Yose of the Mishnah is Rabbi Yose ben Ḥalafta. The first flag marks the desecrators of the Name hanged with Rizpah watching, the second a night passing. The blasphemer may not stay overnight; the desecrators stayed for months. Rebbi Eliezer ben Jacob is not named, since the catalog has two entries for that name and nothing here decides. -/
namespace Talmud.HangingTheBlasphemerAndRizpahsVigil
open Catalog

def paragraph1 : List String := ["משנה:", "כֵּיצַד", "תּוֹלִין", "אוֹתוֹ.", "מְשַׁקְּעִין", "אֶת", "הַקּוֹרָה", "בָאָרֶץ", "וְהָעֵץ", "יוֹצֵא", "מִמֶּנּוּ.", "וּמַקִּיף", "שְׁתֵּי", "יָדָיו", "זוֹ", "עַל", "גַּבֵּי", "זוֹ", "וְתוֹלֶה", "אוֹתוֹ.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַקּוֹרָה", "מֻטָּה", "עַל", "הַכֹּתֶל", "וְתוֹלֶה", "אוֹתוֹ", "כְּדֶרֶךְ", "שֶׁהַטַּבָּחִין", "עוֹשִׂין.", "תּוֹלִין", "וּמַתִּירִין", "אוֹתוֹ", "מִיָּד", "וְאִם", "לָן", "עוֹבֵר", "עָלָיו", "בְּלֹא", "תַעֲשֶׂה", "שֶׁנֶּאֱמַר", "לֹא", "תָלִין", "נִבְלָתוֹ", "עַל", "הָעֵץ", "כִּי", "קָבוֹר", "תִּקְבְּרֶנּוּ", "בַּיּוֹם", "הַהוּא", "כִּי", "קִלְלַת", "אֱלֹהִים", "תָּלוּי", "כְּלוֹמַר", "מִפְּנֵי", "מַה", "זֶה", "תָּלוּי.", "מִפְּנֵי", "שֶׁבֵּרַךְ", "אֶת", "הַשֵּׁם", "וְנִמְצָא", "שֵׁם", "שָׁמַיִם", "מִתְחַלֵּל:"]
def paragraph2 : List String := ["הלכה:", "תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "זֶה", "חוֹמֶר", "בִּמְחַלֵּל", "מִבִּמְגַדֵּף", "וְזֶה", "חוֹמֶר", "בִּמְגַדֵּף", "מִבִּמְחַלֵּל.", "בִּמְגַדֵּף", "כְּתִיב", "לֹא", "תָלִין", "נִבְלָתוֹ", "עַל", "הָעֵץ.", "וּבִמְחַלֵּל", "כְּתִיב", "וַתִּקַּח", "רִצְפָּה", "בַת", "אַיָּה", "אֶת", "הַשַּׂק", "וַתַּטֵּהוּ", "עַל", "הַצּוּר", "מִתְּחִילַּת", "קָצִיר", "עַד", "נִתַּךְ", "מַיִם", "עֲלֵיהֶם.", "מְלַמֵּד", "שֶׁהָיוּ", "תְלוּיִין", "מִי״ו", "בְּנִיסָן", "עַד", "י״ז", "בְּמַרחֶשְׁוָן."]

def words : List String := paragraph1 ++ paragraph2
abbrev transgresses (hung takenDown : Bool) := hung && !takenDown
abbrev leftHanging (desecrator overnight : Bool) := desecrator || !overnight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 4 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַקּוֹרָה"]) else
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 94).take 4 = ["וַתִּקַּח", "רִצְפָּה", "בַת", "אַיָּה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 36).take 6 = ["וְאִם", "לָן", "עוֹבֵר", "עָלָיו", "בְּלֹא", "תַעֲשֶׂה"]) ∧
    (transgresses true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 85).take 7 = ["בִּמְגַדֵּף", "כְּתִיב", "לֹא", "תָלִין", "נִבְלָתוֹ", "עַל", "הָעֵץ."]) ∧
    (leftHanging d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HangingTheBlasphemerAndRizpahsVigil
