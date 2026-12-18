import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:1:2. An expedited journey of five days replaces the expected ten in the proposed divorce scenario.
MODEL: Model the surprise interval only, without settling which designation or place determines effectiveness.
-/
namespace Talmud.UnexpectedDocumentArrival
open Catalog

def test (a e t : Nat) := a≤t ∧ t<e

def attribution2 : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁהָיְתָה", "אוֹכֶלֶת", "בִּתְרוּמָה", "כו׳.", "נִיחָא", "מֵת", "בַּעֲלֵיךְ.", "גִּירְשָׁךְ.", "רַבָּנִין", "אָמְרִין", "כְּמִשְׁנָה", "רִאשׁוֹנָה.", "שֶׁכֵּן", "אֲרוּסָה", "בַת", "יִשְׂרָאֵל", "אוֹכֶלֶת", "בִּתְרוּמָה", "וְאָבִיהָ", "מְקַבֵּל", "אֶת", "גִּיטָּהּ.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "וַאֲפִילוּ", "תֵימַר", "כְּמִשְׁנָה", "אַחֲרוֹנָה.", "תִּיפָּתֵר", "שֶׁאָמְרָה", "לוֹ", "הֲבֵא", "גִיטִּי", "מִמָּקוֹם", "פְּלוֹנִי", "וְהָיָה", "דַרְכּוֹ", "לְהָבִיא", "לָהּ", "בַּעֲשָׂרָה", "יָמִים", "וּמָצָא", "סוּס", "רָץ", "וְהֵבִיא", "לָהּ", "לַחֲמִשָּׁה", "יָמִים.", "וְלֹא", "רִבִּי", "לִיעֶזֶר", "כְּרִבִּי", "לָעְזָר.", "דְּתַנִּינָן", "רִבִּי", "לָעְזָר", "אוֹסֵר", "מִיַּד.", "וְלֹא", "מוֹדֵי", "רִבִּי", "לָעְזָר", "שֶׁאִם", "אָמְרָה", "הֲבֵא", "לִי", "גִיטִּי", "מִמָּקוֹם", "פְּלוֹנִי", "שֶׁהִיא", "אוֹכֶלֶת", "בִּתְרוּמָה", "עַד", "שֶׁמַּגִּיעַ", "גֶּט", "לְאוֹתוֹ", "מָקוֹם.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "מִכֵּיוָן", "שֶׁאָמְרָה", "לוֹ", "הֲבֵא", "לִי", "גִיטִּי", "מִמָּקוֹם", "פְּלוֹנִי", "כְּמִי", "שֶׁאָמְרָה", "לוֹ", "לֹא", "יְהֵא", "גֶט", "אֶלָּא", "לַעֲשָׂרָה", "יָמִים", "מַה", "שֶׁאָכְלָה", "בְּהֵיתֵר", "אָכְלָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution2.drop 24).take 3 = ["רִבִּי", "לִיעֶזֶר", "אוֹמֵר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution2.drop 57).take 3 = ["רִבִּי", "לָעְזָר", "אוֹסֵר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 81).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  false

theorem criterion (a e t : Nat) (h : test a e t) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (a<e ∧ (t-a)+(e-t)=e-a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (test 5 10 t ↔ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.UnexpectedDocumentArrival
