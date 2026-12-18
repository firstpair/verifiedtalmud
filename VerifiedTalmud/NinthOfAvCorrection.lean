import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 6:6:6. Rabbi Abba bar Zavda reports a proposal to abolish the fast. Rabbi Elazar narrows the report to a ninth of Av displaced by Shabbat.
MODEL: Count cancellations under the rival descriptions in a sample of ordinary and displaced occurrences. Neither is the accepted decision to defer a displaced fast by one day.
-/
namespace Talmud.NinthOfAvCorrection
open Catalog

def test (v : Person) (ordinary displaced cancellations : Nat) := v=«rebbi-abba-b-zavida» ∧ cancellations=ordinary+displaced ∨ v=«rabbi-elazar-b-pedat» ∧ cancellations=displaced

def attribution6 : List String := ["רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "זִימְרָה.", "טַעֲמָא", "דְהֵן", "תַּנָּיָיא.", "פְּרוּ", "וּרְבוּ", "וּמִלְאוּ", "אֶת", "הָאָרֶץ", "וְכִבְשׁוּהָ.", "וּכְבָשָׁהּ", "כְתִיב.", "מִי", "דַרְכּוֹ", "לִכְבּוֹשׁ.", "הָאִישׁ.", "לֹא", "הָאִשָּׁה.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "אַבָּהוּ", "רִבִּי", "יִצְחָק", "בַּר", "מַרְיוֹן", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָה", "בְשֵׁם", "רִבִּי", "יוּדָן", "נְשִׂיָיא.", "אִם", "תּוֹבַעַת", "לְהִינָּשֵׂא", "הַדִּין", "עִמָּהּ.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "אָמַר", "לֵיהּ", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא.", "עִמָּךְ", "הָיִיתִי.", "לֹא", "אִתְאֲמָרַת", "אֶלָּא", "אִם", "הָיְתָה", "תוֹבַעַת", "לְהִינָּשֵׂא", "הַדִּין", "עִמָּהּ.", "הָדָא", "הוּא", "דְתַנִּינָן", "תַּמָּן.", "שַׁבָּת", "שֶׁחָלָה", "תִשְׁעָה", "בְאַב", "לִהְיוֹת", "בְתוֹכָהּ", "אֲסוּרִין", "מִלְּסַפֵּר", "וּמִלְּכַבֵּס.", "וּבַחֲמִישִׁי", "מוּתָּרִין", "מִפְּנֵי", "כְבוֹד", "הַשַּׁבָּת.", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "בִּיקֵּשׁ", "רִבִּי", "לַעֲקוֹר", "תִּשְׁעָה", "בְאַב", "וְלֹא", "הִנִּיחוּ", "לוֹ.", "אָמַר", "לוֹ", "רִבִּי", "לָעְזָר.", "עִמָּךְ", "הָיִיתִי.", "וְלֹא", "אִיתְאֲמָרַת", "אֶלָּא", "בִּיקֵּשׁ", "רִבִּי", "לַעֲקוֹר", "תִּשְׁעָה", "בְאַב", "שֶׁחָל", "לִהְיוֹת", "בְּשַׁבָּת", "וְלֹא", "הִנִּיחוּ", "לוֹ.", "אָמַר.", "הוֹאִיל", "וְנִדְחֶה", "יִדָּחֶה.", "אָמְרוּ", "לוֹ", "יִדְחֶה", "לְמָחָר.", "וְקָרָא", "עֲלֵיהֶם", "טוֹבִים", "הַשְּׁנַיִם", "מִן", "הָאֶחָד."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-zemina» then decide ((attribution6.drop 3).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "זִימְרָה."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution6.drop 24).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 26).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rebbi-isaac-b-marion» then decide ((attribution6.drop 28).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "מַרְיוֹן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution6.drop 31).take 4 = ["מַרְיוֹן", "בְּשֵׁם", "רִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution6.drop 36).take 5 = ["כְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "רִבִּי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution6.drop 40).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution6.drop 44).take 4 = ["וְרִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rebbi-isaac-b-haqula» then decide ((attribution6.drop 48).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָה"]) else
  if p = «rabbi-yehudah-nesia-(ii)» then decide ((attribution6.drop 53).take 3 = ["רִבִּי", "יוּדָן", "נְשִׂיָיא."]) else
  if p = «rabi» then decide ((attribution6.drop 113).take 6 = ["בִּיקֵּשׁ", "רִבִּי", "לַעֲקוֹר", "תִּשְׁעָה", "בְאַב", "וְלֹא"]) else
  false

theorem criterion (o d a b : Nat) (h : test «rebbi-abba-b-zavida» o d a) (k : test «rabbi-elazar-b-pedat» o d b) :
    (participant «rebbi-yose-b-zemina» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rebbi-isaac-b-marion» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rebbi-isaac-b-haqula» = true ∧
     participant «rabbi-yehudah-nesia-(ii)» = true ∧
     participant «rabi» = true) ∧
    (a-b=o ∧ (a=b ↔ o=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rebbi-abba-b-zavida»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (o d a b : Nat) (h : test «rebbi-abba-b-zavida» o d a) (k : test «rabbi-elazar-b-pedat» o d b) :
    (participant «rebbi-yose-b-zemina» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rebbi-isaac-b-marion» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rebbi-isaac-b-haqula» = true ∧
     participant «rabbi-yehudah-nesia-(ii)» = true ∧
     participant «rabi» = true) ∧
    ((b=0 ∧ a>0) ↔ d=0 ∧ o>0) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rebbi-abba-b-zavida»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.NinthOfAvCorrection
