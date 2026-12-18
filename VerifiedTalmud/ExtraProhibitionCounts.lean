import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:1:9. Rabbi Shmuel bar Sustrai asks about two grounds and the extension to a third for the other class.
MODEL: Treat the proposed counts as independent for arithmetic comparison only. Neither stacking nor its practical consequence is assumed.
-/
namespace Talmud.ExtraProhibitionCounts
open Catalog

def test (v : Person) (a b n : Nat) := v=«rabbi-shmuel-b-sustrai» ∧ (n=2*a+3*b)

def attribution9 : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "סוֹסַרְטִי", "בָּעֵי.", "מֵעַתָּה", "הָאוֹכֵל", "אֵבֶר", "מִן", "הַחַי", "מִן", "הַטְּהוֹרִין", "יְהֵא", "חַיָיב", "שְׁתַּיִם.", "מִשּׁוּם", "לֹא", "תֹאכְלוּ", "כָּל", "נְבֵילָה", "וּמִשּׁוּם", "לֹא", "תֹאכַל", "הַנֶּפֶשׁ", "עִם", "הַבָּשָׂר.", "וּמֵשִׁיבִין", "טְהוֹרִין", "עַל", "הַטְּמֵאִים.", "וְכִי", "רִבִּי", "אֱלִיעֶזֶר", "לֹא", "הֵשִׁיב", "טְהוֹרִין", "עַל", "הַטְּמֵאִים.", "מֵעַתָּה", "הָאוֹכֵל", "אֵבֶר", "מִן", "הַחַי", "מִן", "הַטְּמֵאִין", "יְהֵא", "חַיָיב", "שָׁלֹשׁ.", "מִשּׁוּם", "לֹא", "תֹאכַל", "כָּל", "נְבֵילָה", "וּמִשּׁוּם", "לֹא", "תֹאכַל", "הַנֶּפֶשׁ", "עִם", "הַבָּשָׂר", "וּמִשּׁוּם", "וּמִבְּשָׂרָם", "לֹא", "תֹאכֵלוּ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "אָכַל", "חֲמִשָּׁה", "נְמָלִים", "כְּאַחַת", "בְּהֶעֱלֵם", "אֶחָד", "חַיָיב", "עַל", "כָּל", "אַחַת", "וְאַחַת", "מִשּׁוּם", "בִּירְיָיה.", "רְסָסָן", "וַאֲכָלָן", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "וְהוּא", "שֶׁיְּהֵא", "בָהֶן", "כְּזַיִת.", "אָכַל", "מִן", "הָרִיסּוּסִין", "וְיֵשׁ", "בָּהֶן", "כְּזַיִת", "חַיָיב.", "אָכַל", "מִן", "הָרִיסּוּסִין", "כְּזַיִת", "וּנְמָלָה", "חַיָיב", "שְׁתַּיִם.", "אִין", "כֵּינִי", "אָכַל", "מִן", "הָרִיסּוּסִין", "פָּחוֹת", "מִכְּזַיִת", "וְהִשְׁלִים", "לָהֶם", "נְמָלָה", "חַיָיב", "שְׁתַּיִם.", "אִין", "כֵּינִי", "אָכַל", "נְמָלָה", "שֶׁיֵּשׁ", "בָּהּ", "כְּזַיִת", "חַיָיב", "שְׁתַּיִם.", "אַף", "בְּצֵירוּפֵי", "נָזִיר", "כֵּן.", "אָכַל", "מִן", "הַצֵּירוּפִין", "וְיֵשׁ", "בָּהֶן", "כְּזַיִת", "חַיָיב.", "אָכַל", "מִן", "הַצֵּירוּפִין", "כְּזַיִת", "וָעֲנָבָה", "חַיָיב", "שְׁתַּיִם.", "אִין", "כֵּינִי", "אָכַל", "עֲנָבָה", "שֶׁיֵּשׁ", "בָּהּ", "כְּזַיִת", "חַיָיב", "שְׁתַּיִם.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּל", "הָאִיסּוּרִין", "מִצְטָרְפִין", "לִלְקוֹת", "עֲלֵיהֶן", "כְּזַיִת", "וּנְמָלָה", "חַיָיב", "שְׁתַּיִם.", "אִין", "כֵּינִי", "אָכַל", "מִן", "הָאִיסּוּרִין", "פָּחוֹת", "מִכְּזַיִת", "וְהִשְׁלִים", "לָהֶן", "נְמָלָה", "חַיָיב", "שְׁתַּיִם.", "אִין", "כֵּינִי", "אָכַל", "נְמָלָה", "שֶׁיֵּשׁ", "בָּהּ", "כְּזַיִת", "חַיָיב", "שְׁתַּיִם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution9.drop 31).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  if p = «rabbi-abahu» then decide ((attribution9.drop 155).take 5 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution9.drop 66).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 158).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem criterion (a b n : Nat) (q : test «rabbi-shmuel-b-sustrai» a b n) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (n-2*(a+b)=b ∧ n≤3*(a+b)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c d n : Nat) (q : test «rabbi-shmuel-b-sustrai» a b n) (h : test «rabbi-shmuel-b-sustrai» c d n) (k : a+b=c+d) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (a=c ∧ b=d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ExtraProhibitionCounts
