import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:1:12. Rabbi Yehuda reverses the Sabbath and sabbatical planting schedules in the comparison cited about inadvertence.
MODEL: Model uprooting alone. Let s mean Sabbath rather than the seventh year, i deliberate planting and y selecting Rabbi Yehuda’s account.
-/
namespace Talmud.PlantingPolicyExchange
open Catalog

def test (v : Person) (s i y : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (i ∨ (s ↔ y))

def attribution12 : List String := ["תַּנֵּי.", "לֹא", "תְמַלֵּא", "אִשָּׁה", "קְדֵירָה", "עֲסִיסִיּוֹת", "וְתוּרְמוֹסִין", "וְתִתְּנֵם", "לְתוֹךְ", "הַתַּנּוּר", "עֶרֶב", "שַׁבָּת", "עִם", "חֲשֵׁיכָה.", "וְאִם", "נָתְנָה", "מוֹצָאֵי", "שַׁבָּת", "אֲסוּרִין", "בִּכְדֵי", "שֶׁיֵיעָשׂוּ", "רִבִּי", "אָחָא", "אָמַר.", "בְּמֵזִיד.", "כְּרִבִּי", "מֵאִיר.", "רִבִּי", "יוֹסֵי", "אָמַר.", "בְּשׁוֹגֵג.", "כְּרִבִּי", "יוּדָה.", "אָמַר", "רִבִּי", "מָנָא.", "יְאוּת", "אָמַר", "רִבִּי", "יוֹסֵי", "רַבִי.", "הַנּוֹטֵעַ", "בַּשַּׁבָּת", "שׁוֹגֵג", "יְקַיֵים.", "מֵזִיד", "יַעֲקוֹר.", "וּבַשְּׁבִיעִית", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "יַעֲקוֹר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "חִילּוּף", "הַדְּבָרִים.", "הַנּוֹטֵעַ", "בַּשַּׁבָּת", "בֵּין", "בְּשׁוֹגֵג", "בֵּין", "בְּמֵזִיד", "יַעֲקוֹר.", "וּבַשְּׁבִיעִית", "שׁוֹגֵג", "יְקַיֵים", "וּמֵזִיד", "יַעֵקוֹר.", "לָמָּה.", "מִפְּנֵי", "שֶׁהֲנָיַית", "שַׁבָּת", "עָלָיו.", "וְכָאן.", "מִכֵּיוָן", "שֶׁאַתְּ", "אוֹמֵר.", "יַמְתִּין", "לְמוֹצָאֵי", "שַׁבָּת", "כְּדֵי", "שֶׁיֵּיעָשׂוּ.", "כְּמִי", "שֶׁלֹּא", "נֶהֱנֶה", "מַחְמַת", "שַׁבָּת", "כְּלוּם.", "וּמַה", "טַעֲמוֹן", "דְּרַבָּנִן.", "נֶחְשְׁדוּ", "עַל", "הַשְּׁבִיעִית", "וְלֹא", "נֶחְשְׁדוּ", "עַל", "הַשַּׁבָּתוֹת.", "דָּבָר", "אַחֵר.", "מוֹנִין", "לַשְּׁבִיעִיוֹת", "וְאֵין", "מוֹנִין", "לַשַּׁבָּתוֹת.", "הֵיךְ", "עֲבִידָה.", "נָטַע", "פָּחוּת", "מִשְּׁלֹשִׁים", "יוֹם", "לִפְנֵי", "שְׁבִיעִית", "וְנִכְנְסָה", "שְׁבִיעִית.", "אִין", "תֵּימַר.", "חֲשָׁד.", "אֵין", "כָּאן", "חֲשָׁד.", "אִין", "תֵּימַר.", "מִינְיָין.", "אֵין", "כָּאן", "מִינְיָין.", "נָטַע", "פָּחוּת", "מִשְּׁלֹשִׁים", "יוֹם", "לִפְנֵי", "שְׁמִינִית", "וְנִכְנְסָה", "שְׁמִינִית.", "אִין", "תֵּימַר.", "חֲשָׁד.", "יֵשׁ", "כָּאן", "חֲשָׁד.", "אִין", "תֵּימַר.", "מִינְיָין.", "יֵשׁ", "כָּאן", "מִינְיָין.", "וַתְיָיא", "כְּמָאן", "דְּאָמַר.", "מִפְּנֵי", "הַחֲשָׁד.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "מִפְּנֵי", "הַמִּינְיָין.", "קָנְסוּ", "בְשׁוֹגֵג", "מִפְּנֵי", "הַמֵּזִיד."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution12.drop 21).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-meir» then decide ((attribution12.drop 25).take 2 = ["כְּרִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution12.drop 27).take 3 = ["רִבִּי", "יוֹסֵי", "אָמַר."]) else
  if p = «mana-stove» then decide ((attribution12.drop 34).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem criterion (s i : Prop) :
    (participant «rav-aha» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-stove» = true) ∧
    (test «rabbi-yehudah-b-ilai» s i True ∧ test «rabbi-yehudah-b-ilai» s i False ↔ i) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s i y : Prop) :
    (participant «rav-aha» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-stove» = true) ∧
    ((test «rabbi-yehudah-b-ilai» s i y ↔ test «rabbi-yehudah-b-ilai» (¬s) i (¬y)) ∧ (¬test «rabbi-yehudah-b-ilai» s i y → test «rabbi-yehudah-b-ilai» (¬s) i y)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PlantingPolicyExchange
