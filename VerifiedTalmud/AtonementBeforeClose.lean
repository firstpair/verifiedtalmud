import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:5. Rabbi Zeira allows an effect within the day as against an end-only account.
MODEL: Fix the no-goat case explicit in Hebrew but omitted in English. Use elapsed units up to the close.
-/
namespace Talmud.AtonementBeforeClose
open Catalog

def test (v : Person) (e t : Nat) := v=«rav-zera» ∧ (0<t ∧ t≤e)

def attribution5 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "זוֹ", "דִבְרֵי", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "וְרִבִּי", "יִשְׁמָעֵאל", "וְרִבִּי", "עֲקִיבָה.", "אֲבָל", "דִּבְרֵי", "חֲכָמִים.", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "מְכַפֵּר.", "אִם", "אֵין", "שָׂעִיר.", "הַיּוֹם", "מְכַפֵּר.", "כֵּיצַד", "הוּא", "מְכַפֵּר.", "רִבִּי", "זְעוּרָה", "אָמַר.", "כָּל", "שֶׁהוּא.", "רִבִּי", "חֲנַנְיָה", "אוֹמֵר.", "בַּסּוֹף.", "מַה", "מַפְקָא", "מִבֵּינֵיהוֹן.", "מֵת.", "מָרַד.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "זְעוּרָה", "כְבַר", "כִּיפֵּר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "חֲנַנְיָה", "לֹא", "כִּיפֵּר.", "אָמַר", "רִבִּי", "זְעוּרָה.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "חֲנַנְיָה.", "חוֹמֶר", "בַּשָּׂעִיר", "מַה", "שֶׁאֵין", "בְּיוֹם", "הַכִּיפּוּרִים.", "וּבַיּוֹם", "הַכִּיפּוּרִים", "מַה", "שֶׁאֵין", "בַּשָּׂעִיר.", "שֶׁיּוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "בְּלֹא", "שָׂעִיר.", "וְהַשָּׂעִיר", "אֵינוֹ", "מְכַפֵּר", "אֶלָּא", "בְּיוֹם", "הַכִּיפּוּרִים.", "חוֹמֶר", "בַּשָּׂעִיר.", "שֶׁהַשָּׂעִיר", "מְכַפֵּר", "מִיָּד.", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "מִשֶׁתֶּחְשָׁךְ.", "אָמַר", "רִבִּי", "חוּנָה.", "אִיתְּתָבִת", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "וְאָמַר.", "תִּיפְתָּר", "שֶׁהָיָה", "בְדַעְתָּן", "לְהָבִיא", "שָׂעִיר", "אַחֵר", "וְלֹא", "הֵבִיאוּ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בָּעֵי.", "וְאֵין", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "רוֹאֶה", "אֶת", "הַנּוֹלָד", "וִיכַפֵּר", "מִיָּד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution5.drop 5).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 9).take 2 = ["וְרִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-akiva» then decide ((attribution5.drop 11).take 2 = ["וְרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution5.drop 32).take 3 = ["רִבִּי", "חֲנַנְיָה", "אוֹמֵר."]) else
  if p = «rebbi-huna» then decide ((attribution5.drop 92).take 2 = ["רִבִּי", "חוּנָה."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 96).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 107).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem criterion (e t : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «rav-zera» e t ∧ t≠e ↔ 0<t ∧ t<e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (e : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «rav-zera» e 1 ∧ 1≠e ↔ 2≤e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.AtonementBeforeClose
