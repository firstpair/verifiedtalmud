import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 16:1:9. Rabbi Tarfon contrasts with the reading requiring removal of the divine Names from the specified writings.
MODEL: Count the Names left intact separately under each reading for a finite collection of such texts. Track two disjoint parts without inferring rules about other books.
-/
namespace Talmud.TarfonNameRemoval
open Catalog

def test (v : Person) (a b k : Nat) := v=«rabbi-tarfon» ∧ (k=0 ∧ k≤a+b)

def attribution9 : List String := ["הַגִּילְיוֹנִים", "וְסִיפְרֵי", "מִינִין.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "קוֹרֵעַ", "אַזְכְּרוֹתֵיהֶן", "וְשׂוֹרְפָן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "שׂוֹרְפָן", "הֵן", "וְאַזְכְּרוֹתֵיהֶן.", "אָמַר", "רִבִּי", "טַרְפוֹן.", "אֲקַפֵּחַ", "אֶת", "בָּנַיי", "שֶׁאִם", "יְבוֹאוּ", "לְבֵיתִי", "שֶׁאֲנִי", "שׂוֹרְפָן", "הֵן", "וְאַזְכְּרוֹתֵיהֶן.", "שֶׁאִם", "יִהְיֶה", "הָרוֹדֵף", "רוֹדֵף", "אַחֲרַיי", "שֶׁאֲנִי", "נִמְלַט", "לְתוֹךְ", "בָּתֵּיהֶן", "שֶׁלְעֲבוֹדָה", "זָרָה", "וְאֵינִי", "נִמְלַט", "לְתוֹךְ", "בָּתֵּיהֶן", "שֶׁלְמִינִין.", "שֶׁעוֹבְדֵי", "עֲבוֹדָה", "זָרָה", "אֵינָן", "מַכִּירִין", "אוֹתוֹ", "וְכוֹפְרִין", "בּוֹ.", "אֲבָל", "הַמִּינִין", "מַכִּירִין", "אוֹתוֹ", "וְכוֹפְרִין", "בּוֹ.", "וְעֲלֵיהֶן", "אָמַר", "דָּוִד", "הֲלוֹא", "מְשַׂנְאֶיךָ", "יְי", "אֶשְׂנָא", "וגו׳.", "זֶה", "מִדְרַשׁ", "דָּרְשׁוּ.", "וּמַה", "אִם", "לְהַטִּיל", "שָׁלוֹם", "בֵּין", "אִישׁ", "לְאִשְׁתּוֹ", "אָמַר", "הַכָּתוּב.", "הַשֵׁם", "שֶׁנִּכְתָּב", "בִּקְדוּשָּׁה", "יִמָּחֶה", "עַל", "הַמַּיִם.", "סִיפְרֵי", "מִינִין", "שֶּׁמַּטִּילִין", "אֵיבָה", "וְתַחֲרוּת", "וּמַחֲלוֹקֶת", "בֵּין", "יִשְׂרָאֵל", "לַאֲבִיהֶן", "שֶׁבַּשָּׁמַיִם", "אֵינוֹ", "דִין", "שֲׁיִּשָּׂרְפוּ", "הֵן", "וְאַזְכְּרוֹתֵיהֶן."]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution9.drop 59).take 2 = ["אָמַר", "דָּוִד"]) else
  false

theorem criterion (a b k : Nat) (h : test «rabbi-tarfon» a b k) :
    (participant «king-david» = true) ∧
    (k≠a+b ↔ 0<a ∨ 0<b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbi-tarfon» a b (x+y)) :
    (participant «king-david» = true) ∧
    (test «rabbi-tarfon» a 0 x ∧ test «rabbi-tarfon» 0 b y ∧ a+b-(x+y)=(a-x)+(b-y)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TarfonNameRemoval
