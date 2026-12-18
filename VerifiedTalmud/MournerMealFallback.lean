import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:1:10. The passage orders a neighbor’s room, another room, a partition and finally turning to the wall.
MODEL: Compare the availability of the three prior remedies to the last resort, coding the places in stated order.
-/
namespace Talmud.MournerMealFallback
open Catalog

def test (n r p : Prop) (x : Nat) := (n ∧ x=1) ∨ (¬n ∧ r ∧ x=2) ∨ (¬n ∧ ¬r ∧ p ∧ x=3) ∨ (¬n ∧ ¬r ∧ ¬p ∧ x=4)

def attribution10 : List String := ["אָבֵל", "כָּל", "זְמָן", "שֶׁמֵּתוֹ", "מוּטָּל", "לְפָנָיו", "אוֹכֵל", "אֵצֶל", "חֲבֵירוֹ", "וְאִם", "אֵין", "לוֹ", "חָבֵר", "אוֹכֵל", "בְּבַיִת", "אַחֵר.", "וְאִם", "אֵין", "לוֹ", "בַיִת", "אַחֵר", "עוֹשֶׂה", "מְחִיצָה", "וְאוֹכֵל.", "וְאִם", "אֵינוֹ", "יָכוֹל", "לַעֲשׂוֹת", "מְחִיצָה", "הוֹפֵךְ", "אֶת", "פָּנָיו", "לַכּוֹתֶל", "וְאוֹכֵל.", "וְלֹא", "מֵיסָב", "וְלֹא", "אוֹכֵל", "כָּל", "צוֹרְכוֹ", "וְלֹא", "שׁוֹתֶה", "כָּל", "צוֹרְכוֹ.", "וְלֹא", "אוֹכֵל", "בָּשָׂר", "וְלֹא", "שׁוֹתֶה", "יַיִן.", "וְאֵין", "מְזַמְּנִין", "עָלָיו.", "וְאִם", "בֵּירַךְ", "אֵין", "עוֹנִין", "אַחֲרָיו", "אָמֵן.", "וַאֲחֵרִים", "שֶׁבֵּירְכוּ", "אֵינוֹ", "עוֹנֶה", "אַחֲרֵיהֶן", "אָמֵן.", "הֲדָא", "דְתֵימַר", "בְּחוֹל.", "אֲבָל", "בְּשַׁבָּת", "מֵיסָב", "וְאוֹכֵל.", "וְאוֹכֵל", "בָּשָׂר", "וְשׁוֹתֶה", "יַיִן.", "וְאוֹכֵל", "כָּל", "צוֹרְכוֹ", "וְשׁוֹתֶה", "כָּל", "צוֹרְכוֹ.", "וּמְזַמְּנִין", "עָלָיו.", "וְאִם", "בֵּירַךְ", "עוֹנִין", "אַחֲרָיו", "אָמֵן.", "וַאֲחֵרִים", "שֶׁבֵּירְכוּ", "עוֹנֶה", "אַחֲרֵיהֶן", "אָמֵן.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "הוֹאִיל", "וְהִתַּרְתִּי", "לוֹ", "אֶת", "כָּל", "אֵילּוּ", "חַיְיבֵהוּ", "בִשְׁאָר", "כָּל", "הַמִצְוֹת", "שֶׁל", "תּוֹרָה.", "אִם", "חַיֵּי", "שָׁעָה", "הִתַּרְתָּ", "לוֹ", "חַיֵּי", "עוֹלָם", "לֹא", "כָּל", "שֶׁכֵּן.", "רִבִּי", "יוֹדָה", "בֶּן", "פָּזִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הֲלָכָה", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution10.drop 94).take 5 = ["אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution10.drop 121).take 4 = ["רִבִּי", "יוֹדָה", "בֶּן", "פָּזִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution10.drop 126).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem criterion (n r p : Prop) (x y : Nat) (h : test n r p x) (k : test n r p y) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (x=y ∧ 1≤x ∧ x≤4) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n r : Prop) (x : Nat) (h : test n r False x) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((test n r True x ↔ n ∨ r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MournerMealFallback
