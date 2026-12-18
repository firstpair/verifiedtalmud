import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:11. Two reports of Rabbi Yehoshua’s ruling extend disqualification to the whole or only the point touched.
MODEL: Restrict to the cited impurity comparison. Count equal portions with a nonempty touched part, without deciding the later hallah question.
-/
namespace Talmud.TouchAreaAccounts
open Catalog

def test (v : Person) (n t u : Nat) := 0<t ∧ t≤n ∧ (v=«rabbi-elazar-b-yehudah-of-bartota» ∧ u=n ∨ v=«rabbi-akiva» ∧ u=t)

def attribution11 : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה", "אָמַר", "דְּרִבִּי", "אֶלְעָזָר", "בֶּן", "יְהוּדָה", "אִישׁ", "בִּירְתוֹתָא", "הִיא", "דְּתַנִּינָן", "תַּמָּן", "רִבִּי", "לָעְזָר", "בֶּן", "יְהוּדָה", "אִישׁ", "בִּירְתוֹתָא", "אוֹמֵר", "מִשֵּׁם", "רִבִּי", "יְהוֹשֻׁעַ", "פָּסַל", "אֶת", "כּוּלָּהּ.", "וְרִבִּי", "עֲקִיבָה", "אוֹמֵר", "מִשְּׁמוֹ", "לֹא", "פָסַל", "אֶלָּא", "מְקוֹם", "מַגָּעוֹ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "מָה", "פְלִיגִין.", "בְּשֶׁהוּכְשְׁרָה", "וְאַחַר", "כָּךְ", "נִילּוֹשָׁה", "שֶׁמֵּי", "פֵירוֹת", "מְחוּוָרִין", "לְהַכְשִׁיר.", "אֲבָל", "אִם", "נִילּוֹשָׁה", "וְאַחַר", "כָּךְ", "הוּכְשְׁרָה", "אֵין", "מֵי", "פֵירוֹת", "מְחוּוָרִין", "לְהַכְשִׁיר.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "דִּבְרֵי", "הַכֹּל", "הִיא.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "עְקִיבָה", "אָמַר", "תַּמָּן", "אֵין", "מֵי", "פֵירוֹת", "מְחוּוָרִין", "לְטוּמְאָה", "מוֹדֵי", "הוּא", "הָכָא", "שֶׁמֵּי", "פֵירוֹת", "מְחוּוָרִין", "לַַחַלָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution11.drop 0).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution11.drop 22).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution11.drop 36).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-chiyya» then decide ((attribution11.drop 62).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution11.drop 65).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem criterion (n t u : Nat) (q : test «rabbi-elazar-b-yehudah-of-bartota» n t u) :
    (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rabbi-akiva» n t u ↔ n=t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-elazar-b-yehudah-of-bartota»,«rabbi-akiva»] at * <;> grind

theorem boundary (n t x y : Nat) (q : test «rabbi-elazar-b-yehudah-of-bartota» n t x) (r : test «rabbi-akiva» n t y) :
    (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (x-y=n-t ∧ (y<x ↔ 0<n-t)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-elazar-b-yehudah-of-bartota»,«rabbi-akiva»] at * <;> grind

end Talmud.TouchAreaAccounts
