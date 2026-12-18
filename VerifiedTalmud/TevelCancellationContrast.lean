import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:1:5. Resh Lakish reports Hizkiyah’s majority cancellation and Rabbi Yohanan denies cancellation.
MODEL: Test the majority route alone, requiring positive tevel and excluding separate designation issues.
-/
namespace Talmud.TevelCancellationContrast
open Catalog

def test (v : Person) (t u : Nat) := v=«rabbi-shimon-b-lakish» ∧ 0<t ∧ t<u ∨ v=«rabbi-yochanan-b-napacha» ∧ False

def attribution5 : List String := ["מַיי", "כְּדוֹן", "בְּשֶׁנִּיתְקָן", "רוּבּוֹ", "שֶׁל", "כְּרִי.", "לֹא", "נִתְקָן", "רוּבּוֹ", "שֶׁל", "כְּרִי", "פְּלוּגְתָא", "דְחִזְקִיָּה", "וְרִבִּי", "יוֹחָנָן", "דְּאָמַר", "רֵישׁ", "לָקִישׁ", "בְּשֵׁם", "חִזְקִיָּה", "טֵבֵל", "בָּטֵל", "בְּרוֹב.", "וְרִבִּי", "יוֹחָנָן", "אָמַר", "אֵין", "הַטֵּבֵל", "בָּטֵל", "בְּרוֹב.", "מִכֵּיוָן", "שֶׁנָּתַן", "דַּעְתּוֹ", "לְהַפְרִישׁ", "נִסְתַּיְימָה", "כָּל", "חִיטָּה", "וְחִיטָּה", "בִמְקוֹמָהּ.", "וְאִית", "דְּבָעֵי", "מֵימַר", "כְּהָדָא", "דְתַנֵּי", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "דְּתַנֵּי", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אֵינוֹ", "מוֹצִיא", "לֹא", "עָלָיו", "וְלֹא", "עַל", "מָקוֹם", "אַחֵר.", "עַד", "כְּדוֹן", "לֹא", "נִיתְקַן", "רוּבּוֹ", "שֶׁל", "כְּרִי.", "נִתְקַן", "רוּבּוֹ", "שֶׁל", "כְּרִי.", "וְיָיבֹא", "כְהָדָא", "הָיוּ", "לְפָנָיו", "שְׁנֵי", "כִּרְיִין", "אֶחָד", "הִפְרִישׁ", "מִמֶּנּוּ", "מִקְצָת", "תְּרוּמָה", "וּמַעְשֵׂר", "וְאֶחָד", "הִפְרִישׁ", "מִמֶּנּוּ", "מִקְצָת", "תְּרוּמָה", "וּמַעְשֵׂר", "מָהוּ", "שִׁיִּתְרוֹם", "מִזֶּה", "עַל", "זֶה.", "תַּלְמִידוֹי", "דְרִבִּי", "חִיָיה", "רוֹבָא", "שְׁאָלִין", "לְרִבִּי", "חִיָיה", "רוֹבָא", "אָמַר", "לוֹן", "הַכְּסִיל", "חוֹבֵק", "אֶת", "יָדָיו", "וְאוֹכֵל", "אֶת", "בְּשָׂרוֹ.", "רִבִי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חִיָיה", "רֹבָה", "אֵין", "תּוֹרְמִין", "וְלֹא", "מְעַשְּׂרִין", "מִזֶּה", "עַל", "זֶה."]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution5.drop 18).take 2 = ["בְּשֵׁם", "חִזְקִיָּה"]) else
  if p = «eliezer-ben-yaakov-partial-levy» then decide ((attribution5.drop 43).take 5 = ["דְתַנֵּי", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב."]) else
  if p = «rabbi-chiyya» then decide ((attribution5.drop 115).take 3 = ["רִבִּי", "חִיָיה", "רֹבָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution5.drop 112).take 2 = ["רִבִי", "לָעְזָר"]) else
  false

theorem criterion (t u : Nat) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «eliezer-ben-yaakov-partial-levy» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (test «rabbi-shimon-b-lakish» t u ∧ ¬test «rabbi-yochanan-b-napacha» t u ↔ 1≤t ∧ t+1≤u) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t u : Nat) (h : test «rabbi-shimon-b-lakish» t u) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «eliezer-ben-yaakov-partial-levy» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (test «rabbi-shimon-b-lakish» t (u-1) ↔ t+2≤u) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TevelCancellationContrast
