import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:8. The discussion tests a sacrificial explanation of the added fifth under Resh Lakish and challenges extension to the principal.
MODEL: Record the alternative fine argument as a conditional chain. Let p and f denote classification as fines, d acceptance of the principal evidence, and s a proposed sacrificial status for the fifth. Assume a fine excludes this sacrificial classification.
-/
namespace Talmud.PrincipalFifthDistinction
open Catalog

def test (v : Person) (p f d s : Prop) := v=«rabbi-shimon-b-lakish» ∧ ((d → p) ∧ (p → f) ∧ (f → ¬s))

def attribution8 : List String := ["אָמַר", "רִבִּי", "חִינְנָא", "קוֹמֵי", "רִבִּי", "מָנָא", "וְאִין", "יִסְבּוֹר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כָּל", "מַתְנִיתִין", "דְּרִבִּי", "מֵאִיר", "קְרַיָיא", "דְּרִבִּי", "מֵאִיר.", "וְהָא", "כְתִיב", "וְאִישׁ", "כִּי", "יֹאכַל", "קוֹדֵשׁ", "בִּשְׁגָגָה", "וגו׳.", "אֶלָּא", "מִיסְבַּר", "סָבַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "שֶׁהַחוֹמֶשׁ", "קָרְבָּן.", "וַאֲפִילוּ", "יִסְבּוֹר", "חוֹמֶשׁ", "קָרְבָּן", "קֶרֶן", "קָרְבָּן.", "אָמַר", "רִבִּי", "יוּדָן", "בַּר", "שָׁלוֹם", "מַתְנִיתִין", "אָמְרָה", "שֶׁהַקֶּרֶן", "קְנָס", "דְּתַנִּינָן", "אֵינוֹ", "מְשַׁלֵּם", "תְּרוּמָה", "אֶלָּא", "חוּלִין", "מְתוּקָּנִין", "וְהֵן", "נַעֲשִׂין", "תְּרוּמָה.", "אִלּוּ", "מִמַּה", "שֶׁאָכַל", "הָיָה", "מְשַׁלֵּם", "יֵאוּת.", "וְתַנֵּי", "כֵן", "אָכַל", "תְּרוּמָה", "טְמֵאָה", "מְשַׁלֵּם", "חוּלִין", "טְהוֹרִין", "וְאִם", "שִׁילֵּם", "חוּלִין", "טְמֵאִין", "יָצָא.", "וְלֹא", "דְמֵי", "עֵצִים", "הוּא", "חַיָיב", "לוֹ.", "הָדָא", "אָמְרָה", "שֶׁהַקֶּרֶן", "קְנָס.", "וּכְמַה", "דְתֵימַר", "קֶרֶן", "קְנָס", "וְדִכְוָותָהּ", "חוֹמֶשׁ", "קְנָס.", "אֶלָּא", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּדַעְתֵּיהּ.", "כְּמַה", "דוּ", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "תַּמָּן", "הַכֹּל", "הָיוּ", "בִכְלָל", "לֹא", "תַעֲנֶה", "בְרֵעֲךָ", "עֵד", "שָׁקֵר.", "יָצָא", "זֶה", "וַעֲשִׂיתֶם", "לוֹ", "כַּאֲשֶׁר", "זָמַם", "לַעֲשׂוֹת", "לְאָחִיו", "לְחַיְיבוֹ", "מָמוֹן.", "וְהָכָא", "הַכֹּל", "הָיָה", "בִכְלָל", "וְכָל", "זָר", "לֹא", "יֹאכַל", "קוֹדֶשׁ.", "יָצָא", "וְאִישׁ", "כִּי", "יֹאכַל", "קוֹדֵשׁ", "בִּשְׁגָגָה", "לְחַיְיבוֹ", "מָמוֹן."]

def participant (p : Person) : Bool :=
  if p = «hinena-principal-fifth» then decide ((attribution8.drop 1).take 2 = ["רִבִּי", "חִינְנָא"]) else
  if p = «mana-terumot-payment» then decide ((attribution8.drop 3).take 3 = ["קוֹמֵי", "רִבִּי", "מָנָא"]) else
  if p = «rabbi-meir» then decide ((attribution8.drop 16).take 3 = ["קְרַיָיא", "דְּרִבִּי", "מֵאִיר."]) else
  if p = «yudan-bar-shalom» then decide ((attribution8.drop 43).take 4 = ["רִבִּי", "יוּדָן", "בַּר", "שָׁלוֹם"]) else
  false

theorem criterion (p f d s : Prop) (q : test «rabbi-shimon-b-lakish» p f d s) :
    (participant «hinena-principal-fifth» = true ∧
     participant «mana-terumot-payment» = true ∧
     participant «rabbi-meir» = true ∧
     participant «yudan-bar-shalom» = true) ∧
    ((d → ¬s) ∧ (s → ¬p ∧ ¬d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p f d s : Prop) (q : test «rabbi-shimon-b-lakish» p f d s) :
    (participant «hinena-principal-fifth» = true ∧
     participant «mana-terumot-payment» = true ∧
     participant «rabbi-meir» = true ∧
     participant «yudan-bar-shalom» = true) ∧
    (test «rabbi-shimon-b-lakish» p f True False ↔ p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PrincipalFifthDistinction
