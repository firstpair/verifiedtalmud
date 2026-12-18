import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:2:2. Rabbi Yohanan, Rav and Resh Lakish are assigned different wordings of a minor’s refusal.
MODEL: Follow the distinction between rejecting both marriages and rejecting the levir while affirming the earlier marriage. Model which report applies rather than a general law of refusal.
-/
namespace Talmud.LevirRefusalScope
open Catalog

def test (v : Person) (l r : Prop) := l ∧ (v=«rabbi-yochanan-b-napacha» ∧ ¬r ∨ (v=«rav» ∨ v=«rabbi-shimon-b-lakish») ∧ r)

def attribution2 : List String := ["הלכה:", "הֲרֵי", "אֵילּוּ", "פּוֹטְרוֹת", "צָרוֹתֵיהֶן", "וְצָרוֹת", "צָרוֹתֵיהֶן", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם", "כול׳.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מְמֵאֵנֶת", "הִיא", "בְּיָבָם", "לַעֲקוֹר", "זִיקַת", "הַמֵּת", "לְהַתִּיר", "צָרָה", "לְאָבִיהָ", "וְכַלָּה", "לְחָמִיהָ.", "רַב", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "אֵינָהּ", "מְמֵאֵנֶת", "בְּיָבָם", "לַעֲקוֹר", "זִיקַת", "הַמֵּת", "וּלְהַתִּיר", "צָרָה", "לְאָבִיהָ", "וְכַלָּה", "לְחָמִיהָ.", "רַב", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּבֵית", "שַׁמַּי.", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים", "בְּבַעַל.", "מַה", "אֲנָן", "קַיָימִין.", "אִם", "בְּאוֹמֶרֶת.", "אֵי", "אֶיפְשִׁי", "לֹא", "בְנִישּׂוּאֵיךְ", "וְלֹא", "בְנִישּׂוּאֵי", "אָחִיךְ.", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהִיא", "עוֹקֶרֵת.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בְּאוֹמֶרֶת.", "אֵיפְשִׁי", "בְנִישּׂוּאִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּאוֹמֶרֶת.", "אֵי", "אֶיפְשִׁי", "לֹא", "בְנִישּׂוּאֵיךְ", "וְלֹא", "בְנִישּׂוּאֵי", "אָחִיךְ.", "רַב", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "בְּאוֹמֶרֶת.", "אֵי", "אֶיפְשִׁי", "בְנִישּׂוּאֵיךְ", "אֲבָל", "בְּנִישּׂוּאֵי", "אָחִיךְ", "רוֹצָה", "אֲנִי.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "וְכוּלָּן", "אִם", "מֵתוּ", "אוֹ", "מֵיאֵינוּ", "אוֹ", "נִתְגָּרְשׁוּ", "אוֹ", "שֶׁנִּמְצְאוּ", "אַיילוֹנִיוֹת", "צָרוֹתֵיהֶן", "מוּתָּרוֹת.", "נִתְגָּרְשׁוּ", "וְלֹא", "הִימֶּינּוּ.", "וְדִכְוָותָהּ", "מֵיאֵינוּ", "הִימֶּינּוּ.", "תַּנֵּי", "רִבִּי", "חִיָיה", "כֵן.", "אִם", "מֵיאֵינוּ", "אוֹ", "נִתְגָּרְשׁוּ", "בְחַיֵי", "הַבַּעַל", "צָרוֹתֵיהֶן", "מוּתָּרוֹת.", "לְאַחַר", "מִיתַת", "הַבַּעַל", "צָרוֹתֵיהֶן", "חוֹלְצוֹת", "וְלֹא", "מִתְיַיבְּמוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution2.drop 130).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem criterion (l r : Prop) :
    (participant «rabbi-chiyya» = true) ∧
    ((test «rabbi-yochanan-b-napacha» l r ∨ test «rav» l r) ↔ l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (l r : Prop) (h : test «rabbi-yochanan-b-napacha» l r) :
    (participant «rabbi-chiyya» = true) ∧
    (¬test «rabbi-shimon-b-lakish» l r ∧ test «rabbi-shimon-b-lakish» l (¬r) ∧ test «rav» l (¬r)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.LevirRefusalScope
