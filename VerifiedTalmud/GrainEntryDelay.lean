import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:5. Rabbi Yishmael’s fourteen-year reading offers an alternative to overriding a prohibition at entry.
MODEL: Count elapsed years since entry. Compare this delay alone with an immediate reading of the new-grain restriction, setting aside the purchase and positive-command alternatives.
-/
namespace Talmud.GrainEntryDelay
open Catalog

def test (v : Person) (i : Prop) (x : Nat) := v=«rabbi-yishmael-b-elisha» ∧ ((¬i ∨ 7+7≤x))

def attribution5 : List String := ["רִבִּי", "יוֹנָה", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "בְּשָׁעָה", "שֶׁנִּכְנְסוּ", "יִשְׂרָאֵל", "לָאָרֶץ", "וּמָצָא", "קָמָה", "לֵחָה", "מַהוּ", "שֶׁתְּהֵא", "אֲסוּרָה", "מִשּׁוּם", "חָדָשׁ.", "אָמַר", "לֵיהּ", "לָמָּה", "לֹא.", "עַד", "כְּדוֹן", "לֵחָה", "אֲפִילוּ", "יְבֵישָׁה.", "אָמַר", "לֵיהּ", "אֲפִילוּ", "יְבֵישָׁה", "אֲפִילוּ", "קְצוּרָה.", "מֵעַתָּה", "אֲפִילוּ", "חִטִּין", "בָּעֲלִיָיה.", "כָּךְ", "אֲנִי", "אוֹמֵר", "לֹא", "יֹאכְלוּ", "יִשְׂרָאֵל", "מַצָּה", "בְּלֵילֵי", "הַפֶּסַח.", "אָמַר", "רִבִּי", "יוֹנָה", "מִן", "דְּנַפְקוֹת", "תָּהִית", "דְּלֹא", "אָמְרָת", "לֵיהּ", "שַׁנְיָיה", "הִיא", "שֶׁמִּצְוַות", "עֲשֵׂה", "דוֹחָה", "לְמִצְוַות", "לֹא", "תַעֲשֶׂה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹנָה", "דּוּ", "אָמַר", "מִצְוַת", "עֲשֵׂה", "דוֹחָה", "בְּלֹא", "תַעֲשֶׂה", "אַף", "עַל", "פִּי", "שֶׁאֵינָהּ", "כְּתוּבָה", "בְצִידָּהּ", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "דּוּ", "אָמַר", "אֵין", "מִצְוַת", "עֲשֵׂה", "דוֹחָה", "לְמִצְוַה", "בְּלֹא", "תַעֲשֶׂה", "אֶלָּא", "אִם", "כֵּן", "הָיְתָה", "כְתוּבָה", "בְצִידָּהּ", "מַה", "שֶׁיִהְיוּ", "תַגָּרֵי", "גּוֹיִם", "מוֹכְרִין", "לָהֶ[ם]", "וּכְרִבִּי", "יִשְׁמָעֵאל.", "דְּרִבִּי", "יִשְׁמָעֵאל", "אָמַר", "כָּל", "בִּיאוֹת", "שֶׁנֶּאֶמְרוּ", "בַתּוֹרָה", "לְאַחַר", "אַרְבַּע", "עֶשְׂרֶה", "שָׁנָה", "נֶאֶמְרוּ", "שֶׁבַע", "שֶׁכִּיבְּשׁוּ", "וְשֶׁבַע", "שֶׁחִילְּקוּ.", "הָתִיב", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא", "וְהָכְתִיב", "וַיֹּאכְלוּ", "מֵעֲבוּר", "הָאָרֶץ", "מִמָּחֳרַת", "הַפֶּסַח.", "לֹא", "בְּשִׁשָּׁה", "עָשָׂר.", "הָתִיב", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יוֹסֵי", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "וְהָכְתִיב", "מִמָּחֳרַת", "הַפֶּסַח", "יָצְאוּ", "בְנֵי", "יִשְׂרָאֵל", "בְּיַד", "רָמָה", "לְעֵינַי", "כָל", "מִצְרַיִם.", "לֹא", "בַחֲמִשָּׁה", "עָשָׂר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution5.drop 0).take 3 = ["רִבִּי", "יוֹנָה", "בָּעֵא"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 4).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 143).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-abbin-b-cahana» then decide ((attribution5.drop 125).take 4 = ["רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-elazar-b-yose» then decide ((attribution5.drop 139).take 4 = ["רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יוֹסֵי"]) else
  false

theorem criterion (x : Nat) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-abbin-b-cahana» = true ∧
     participant «rabbi-elazar-b-yose» = true) ∧
    (test «rabbi-yishmael-b-elisha» False x ∧ ¬test «rabbi-yishmael-b-elisha» True x ↔ x<14) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x k : Nat) (q : 7≤x) (h : ¬test «rabbi-yishmael-b-elisha» True x) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-abbin-b-cahana» = true ∧
     participant «rabbi-elazar-b-yose» = true) ∧
    (test «rabbi-yishmael-b-elisha» True (x+k) ↔ 0<k ∧ 7-(x-7)≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.GrainEntryDelay
