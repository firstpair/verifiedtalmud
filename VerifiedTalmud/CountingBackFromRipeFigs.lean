import VerifiedTalmud.Catalog
/-! 5:1:6. Use day indices in the two regular schedules of the discussion. Neither schedule is a universal botanical prediction. -/
namespace Talmud.CountingBackFromRipeFigs
open Catalog

def words : List String := ["רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בָּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא", "מַעַתָּה", "שְׁלִישׁ", "הָרִאשׁוֹן", "לְשֶׁעָבַר", "וּשְׁלִישׁ", "הַשֵּׁינִי", "לָבֹא.", "אָמַר", "לֵיהּ", "שְׁלִישׁ", "הָרִאשׁוֹן", "קָשֶׁה", "לָבוֹא", "מִכֵּיוָן", "שֶׁהוּא", "בָּא", "מִיַּד", "הוּא", "גָדֵל.", "אָמַר", "רִבִּי", "בָּא", "בְּאָרִיס", "אוּמָּן", "יְלִף", "לָהּ", "רִבִּי", "זְעִירָא.", "שְׁמוּאָל", "אָמַר", "שִׁיתִּין", "יוֹמִין", "שִׁיתָה", "עָלֵיי", "שִׁיתָא", "יוֹמִין", "שִׁיתִין", "עָלֵיי.", "תַּנֵּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "מֵהוֹצָאַת", "עָלִין", "וְעַד", "הַפַּגִּין", "חֲמִשִּׁים", "יוֹם", "מִן", "הַפַּגִּין", "וְעַד", "הַשִּׁיתִין", "הַנּוֹבְלוֹת", "חֲמִשִּׁים", "יוֹם", "מִן", "הַשִּׁיתִין", "הַנּוֹבְלוֹת", "וְעַד", "הַתְּאֵנִים", "חֲמִשִּׁים.", "רִבִּי", "אוֹמֵר", "כּוֹלְהֶן", "אַרְבָּעִים", "אַרְבָּעִים", "יוֹם.", "לָקַט", "תְּאֵינָה", "וְאֵינוֹ", "יוֹדֵעַ", "אֵימָתִי", "חָנְטָה", "אָמַר", "רִבִּי", "יוֹנָה", "מוֹנֶה", "מֵאָה", "יוֹמִין", "לְמַפְרֵיעַ", "אִם", "חָל", "לְתוֹכָן", "חֲמִשָּׁה", "עָשָׂר", "בִּשְׁבָט", "וְהוּא", "יוֹדֵעַ", "אֵימָתִי", "חָנְטָה."]

def ripe (start stage : Nat) := start + stage + stage + stage

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 47).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabi» then decide ((words.drop 71).take 2 = ["רִבִּי", "אוֹמֵר"]) else
  if p = «rabbi-yonah» then decide ((words.drop 84).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (start : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 52).take 6 = ["מֵהוֹצָאַת", "עָלִין", "וְעַד", "הַפַּגִּין", "חֲמִשִּׁים", "יוֹם"] ∧
     (words.drop 58).take 7 = ["מִן", "הַפַּגִּין", "וְעַד", "הַשִּׁיתִין", "הַנּוֹבְלוֹת", "חֲמִשִּׁים", "יוֹם"] ∧
     (words.drop 65).take 6 = ["מִן", "הַשִּׁיתִין", "הַנּוֹבְלוֹת", "וְעַד", "הַתְּאֵנִים", "חֲמִשִּׁים."] ∧
     (words.drop 73).take 4 = ["כּוֹלְהֶן", "אַרְבָּעִים", "אַרְבָּעִים", "יוֹם."]) ∧
    (ripe start 50 = ripe start 40 + 30 ∧ ripe start 50 = start + 150) := by
  refine ⟨by decide, ?_⟩
  unfold ripe
  omega

theorem consequence (start stage : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 86).take 4 = ["מוֹנֶה", "מֵאָה", "יוֹמִין", "לְמַפְרֵיעַ"] ∧
     (words.drop 58).take 7 = ["מִן", "הַפַּגִּין", "וְעַד", "הַשִּׁיתִין", "הַנּוֹבְלוֹת", "חֲמִשִּׁים", "יוֹם"]) ∧
    (ripe start stage - 100 = start + stage ∧ 100 ≤ ripe start stage ↔ stage = 50) := by
  refine ⟨by decide, ?_⟩
  unfold ripe
  omega

end Talmud.CountingBackFromRipeFigs
