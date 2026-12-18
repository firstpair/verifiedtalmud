import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:4:9. Rabbi Yonah transmits Reish Lakish’s geographical point. The passage separately excludes cakes that may not be eaten for the full seven days.
MODEL: Compare the two grounds for thanksgiving cakes only. Count consecutive permissible festival days starting on day one. Leave contested Nazirite cases aside.
-/
namespace Talmud.SevenDayEligibility
open Catalog

def test (v : Person) (speaker : Person) (regional : Prop) (days : Nat) (full : Prop) := v=«rabbi-yonah» ∧ speaker=«rabbi-shimon-b-lakish» ∧ regional ∧ (full → 7≤days)

def attribution9 : List String := ["יָכוֹל", "יֵצְאוּ", "יְדֵי", "חוֹבָתָן", "בַּחַלּוֹת", "תּוֹדָה", "וּרְקִיקֵי", "נָזִיר.", "תַּלְמוּד", "לוֹמַר", "שִׁבְעַת", "יָמִים", "מַצּוֹת", "תֹּאכֵלוּ.", "מַצָּה", "נֶאֱכֶלֶת", "כָּל", "שִׁבְעָה.", "וְאֵין", "חַלּוֹת", "תּוֹדָה", "וּרְקִיקֵי", "נָזִיר", "נֶאֱכָלִין", "כָּל", "שִׁבְעָה.", "רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מִמַּה", "שֶׁנֵּאָכְלוּ", "חַלּוֹת", "תּוֹדָה", "וּרְקִיקֵי", "נָזִיר", "בְּכָל", "גְּבוּל", "אֶרֶץ", "יִשְׂרָאֵל", "לֹא", "צָרַךְ", "הַשּׁוֹנֶה", "לְהוֹצִיאָן", "מִמּוֹשָׁב.", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "זֹאת", "אוֹמֶרֶת", "שֶׁנֵּאָכְלוּ", "חַלּוֹת", "תּוֹדָה", "וּרְקִיקֵי", "נָזִיר", "בְּכָל", "עָרֵי", "יִשְׂרָאֵל.", "לְפִיכָךְ", "לֹא", "צָרַךְ", "הַשּׁוֹנֶה", "לְהוֹצִיאָן", "מִמּוֹשָׁב.", "נִיחְא", "חַלּוֹת", "תּוֹדָה.", "וּרְקִיקֵי", "נָזִיר", "אֵינוֹ", "כֵן.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כָּאן", "נְזִירוּת.", "נְזִירוּת", "חוֹבָה", "הִיא.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא.", "תִּיפְתָּר", "שֶׁקָּרְבָה", "חַטָּאתוֹ", "בְשִׁילֹה.", "וְעוֹלָתוֹ", "וּשְׁלָמָיו", "בְּנוֹב", "וְגִבְעוֹן.", "רִבִּי", "חֲנַנְיָה", "רִבִּי", "עֶזְרָה", "בְעוֹן", "קוֹמֵי", "רִבִּי", "מָנָא.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "בְּשֵׁם", "רִבִּי", "יוֹסֵה.", "שַׁלְמֵי", "חֲגִיגָה", "הַבָּאִים", "בְּבָמָה", "כְּשֵׂירִים", "אֶלָּא", "שֶׁלֹּא", "עָלוּ", "לַבַּעֲלִים", "לְשֵׁם", "חוֹבָה.", "אֶלָּא", "כְרִבִּי", "יְהוּדָה.", "דְּרִבִּי", "יְהוּדָה", "אָמַר.", "חַטָּאת", "וּפֶסַח", "לְיָחִיד", "בְּבָמָה", "גְדוֹלָה.", "אֵין", "חַטָּאת", "וּפֶסַח", "לְיָחִיד", "בְּבָמָה", "קְטַנָּה.", "לֹא", "אַתְיָא", "אֶלָּא", "כְרִבִּי", "שִׂמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "אָמַר.", "מִכֵּיוָן", "שֶׁנִּזְרַק", "עָלָיו", "אֶחָד", "מִן", "הַדָּמִים", "הוּתַּר", "הַנָּזִיר", "לִשְׁתּוֹת", "בַּיַּיִן", "וְלִיטַּמֵּא", "לַמֵּתִים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 48).take 3 = ["רִבִּי", "יוֹסֵה", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 79).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-abbin-b-cahana» then decide ((attribution9.drop 88).take 4 = ["רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution9.drop 100).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rabbi-ezra» then decide ((attribution9.drop 102).take 2 = ["רִבִּי", "עֶזְרָה"]) else
  if p = «mana-nazirite-wafers» then decide ((attribution9.drop 106).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution9.drop 127).take 2 = ["כְרִבִּי", "יְהוּדָה."]) else
  if p = «shimon-bar-yochai» then decide ((attribution9.drop 146).take 2 = ["כְרִבִּי", "שִׂמְעוֹן."]) else
  false

theorem criterion (r : Prop) (d : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abbin-b-cahana» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-ezra» = true ∧
     participant «mana-nazirite-wafers» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (test «rabbi-yonah» «rabbi-shimon-b-lakish» r d False ∧ ¬test «rabbi-yonah» «rabbi-shimon-b-lakish» r d True ↔ r ∧ d<7) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yonah»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (r : Prop) (d k : Nat) (h : test «rabbi-yonah» «rabbi-shimon-b-lakish» r d False) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abbin-b-cahana» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-ezra» = true ∧
     participant «mana-nazirite-wafers» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (test «rabbi-yonah» «rabbi-shimon-b-lakish» r (d+k) True ↔ 7-d≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yonah»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SevenDayEligibility
