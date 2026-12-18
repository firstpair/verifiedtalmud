import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:5:13. Rabbi Yonah and his colleague restrict the question of counting from the second closure.
MODEL: Count elapsed whole days from first closure. The stricter reading restarts the seven only when transfer was contemplated and occurs within seven. This tests that reading without preferring it.
-/
namespace Talmud.ReburialSecondClosure
open Catalog

def test (v : Person) (i : Prop) (d e : Nat) := v=«rabbi-yonah» ∧ (((i ∧ d<7 ∧ e=d+7) ∨ ((¬i ∨ 7≤d) ∧ e=7)))

def attribution13 : List String := ["הֲרֵי", "שֶׁמְפַנִּין", "אוֹתוֹ", "מִקֶּבֶר", "לְקֶבֶר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מִשֶּׁיִיסָּתֵם", "הַגּוֹלֵל", "הָרִאשׁוֹן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מִשֶּׁיִסָּתֵם", "הַגּוֹלֵל", "הַשֵּׁינִי.", "רִבִּי", "יוֹנָה", "הֲוָה", "לֵיהּ", "עוֹבְדָה.", "שָׁאַל", "לְרִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִן.", "אָמַר", "לֵיהּ.", "מִשֶּׁיִּסָּתֵם", "הַגּוֹלֵל", "הָרִאשׁוֹן.", "רִבִּי", "יִרְמְיָה", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "שָׁאַל", "לְרִבִּי", "זְעוּרָה.", "שָׁאַל", "רִבִּי", "זְעוּרָה", "לְרִבִּי", "אִמִּי.", "אָמַר", "לֵיהּ.", "מִשֶּׁיִּיסָּתֵם", "הַגּוֹלֵל", "הַשֵּׁינִי.", "אֲתַא", "לְגַבֵּיהּ.", "אֲמַר", "לֵיהּ.", "לְחוּמָרָא", "הוֹרִי", "לָךְ.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "תְּרֵיהוֹן", "אָמְרִין.", "הָדָא", "דַתְּ", "אָמַר.", "בְּתוֹךְ", "שִׁבְעָה.", "אֲבָל", "לְאַחַר", "שִׁבְעָה", "כְּבָר", "עָבַר", "הָאֵבֶל.", "בְּשֶּׁנָּתְנוּ", "דַּעְתָּן", "לְפַנּוֹתוֹ.", "אֲבָל", "אִם", "לֹא", "נָתַן", "דַּעְתּוֹ", "לְפַנּוֹתוֹ", "מִשֶּׁיִיסָּתֵם", "הַגּוֹלֵל", "הָרִאשׁוֹן.", "כְּהָדָא.", "(גַּמְלִיֵיל)", "[גַּמְלִיאֵל]", "דִּיקוֹנְתִּיָּה", "קָבְרוּנֵיהּ", "בּוּרְסָאיֵי", "גַּבּוֹן.", "בָּתָר", "תְּלָתָא", "יוֹמִין", "אִימְלְכוֹן", "מְחַזְרָא", "יָתֵיהּ.", "אֲתוֹן", "וּשְׁאָלוֹן", "לְרִבִּי", "סִימוֹן.", "אֲמַר", "לוֹן", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מִכֵּיוָן", "שֶׁלֹּא", "נָתַתֶּם", "דַּעְתְּכֶם", "לַפַנּוֹתוֹ", "מִשֶּׁיִיסָּתֵם", "הַגּוֹלֵל", "הָרִאשׁוֹן.", "יֵישׁוּעַ", "אֲחוֹי", "דְדוֹרַיי", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "אֲתַא", "שְׁאַל", "לְרִבִּי", "אַבָּהוּ.", "אֲמַר", "לֵיהּ.", "מִשֶּׁיִּסָּתֵם", "הַגּוֹלֵל", "הַשֵּׁינִי.", "אָמַר", "לֵיהּ", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "עִמָּךְִ", "הָיִיתִי", "וּשְׁאַלְתִּינָהּ", "לְרִבִּי", "אֶבְוּדַּמָא", "דְמִן", "חֵיפָה.", "אָמַר.", "מִשֶּׁיִיסָּתֵם", "הַגּוֹלֵל", "הָרִאשׁוֹן.", "אֲמַר", "לֵיהּ.", "אֲנָא", "לָא", "שְׁמָעִית.", "אִין", "שָׁמַעַת", "פּוּק", "וְהוֹרִי."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hananiah-the-colleague-of-the-rabbis» then decide ((attribution13.drop 23).take 4 = ["לְרִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִן."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution13.drop 32).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((attribution13.drop 40).take 3 = ["שָׁאַל", "רִבִּי", "זְעוּרָה"]) else
  if p = «rabbi-ammi» then decide ((attribution13.drop 43).take 2 = ["לְרִבִּי", "אִמִּי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution13.drop 59).take 2 = ["וְרִבִּי", "יוֹסֵה"]) else
  if p = «gamliel-of-yakontia» then decide ((attribution13.drop 88).take 2 = ["[גַּמְלִיאֵל]", "דִּיקוֹנְתִּיָּה"]) else
  if p = «rabbi-simon» then decide ((attribution13.drop 101).take 2 = ["לְרִבִּי", "סִימוֹן."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution13.drop 108).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «jesua-brother-of-dorai» then decide ((attribution13.drop 120).take 3 = ["יֵישׁוּעַ", "אֲחוֹי", "דְדוֹרַיי"]) else
  if p = «dorai-brother-of-jesua» then decide ((attribution13.drop 122).take 1 = ["דְדוֹרַיי"]) else
  if p = «rabbi-abahu» then decide ((attribution13.drop 128).take 2 = ["לְרִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution13.drop 137).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «rebbi-eudaimon-from-haifa» then decide ((attribution13.drop 144).take 4 = ["לְרִבִּי", "אֶבְוּדַּמָא", "דְמִן", "חֵיפָה."]) else
  false

theorem criterion (i : Prop) (d e : Nat) (h : test «rabbi-yonah» i d e) :
    (participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «gamliel-of-yakontia» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «jesua-brother-of-dorai» = true ∧
     participant «dorai-brother-of-jesua» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rebbi-eudaimon-from-haifa» = true) ∧
    (7<e ↔ i ∧ 0<d ∧ d<7) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (i : Prop) (d e : Nat) (h : test «rabbi-yonah» i d e) :
    (participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «gamliel-of-yakontia» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «jesua-brother-of-dorai» = true ∧
     participant «dorai-brother-of-jesua» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rebbi-eudaimon-from-haifa» = true) ∧
    (e≤13 ∧ (e=13 ↔ i ∧ d=6)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ReburialSecondClosure
