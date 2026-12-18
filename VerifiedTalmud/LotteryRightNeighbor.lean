import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:16. Rabbi Bon bar Hiyya infers rightward motion from the right-hand assistant, met by a leftward alternative.
MODEL: Follow the Hebrew patronymic rather than English Yose ben Abun. Number from the winner and compare the immediate successor at one with the predecessor at n minus one.
-/
namespace Talmud.LotteryRightNeighbor
open Catalog

def test (v : Person) (n x : Nat) := v=«rebbi-abun-b-rebbi-hiyya» ∧ (2≤n ∧ x=1)

def attribution16 : List String := ["אֵין", "מוֹצִיאִין", "אֲגוּדָּל", "בַּמִּקְדָּשׁ.", "מִפְּנֵי", "הָרַמָּאִין.", "אֵין", "אוֹמְרִין", "(מִמֶּנּוּ)", "[מִמִּי]", "בַּמִּקְדָּשׁ.", "אֶלָּא", "הַמְמוּנֶּה", "הָיָה", "מַגְבִּיהַּ", "מִצְנַפְתּוֹ", "שֶׁלְאֶחָד", "מֵהֶן", "וְהֵן", "יוֹדְעִין", "שֶׁמִּמֶּנּוּ", "הָיָה", "הַפַּיִיס", "(מְהַלֵּךְ)", "[מַתְחִיל].", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "לְאוֹהָבוֹ", "אוֹ", "לִקְרוֹבוֹ.", "כְּמִין", "קּוֹכְלִיַיס", "הָיוּ", "עוֹשִׂין.", "כֵּיצַד", "הָיָה", "הַפַּיִיס", "מְהַלֵּךְ.", "לִימִין", "לִשְׂמֹאל.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "מִן", "מַה", "דְתַנֵּי.", "מִי", "שֶׁזָּכָה", "בִקְטוֹרֶת", "אוֹמֵר", "לָזֶה", "שֶׁעַל", "יְמִינוֹ.", "אוּף", "אַתְּ", "לְמַחְתָּה.", "הָדָא", "אָמְרָה.", "לִימִין", "הַפַּיִיס", "מְהַלֵּךְ.", "תַּלְמִידוֹי", "דְרִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "חִילפַיי.", "הָכֵינִי.", "לִשְׂמֹאל", "הַפַּיִיס", "מְהַלֵּךְ.", "הַזּוֹכֶה", "זִכֶּה", "לִימִין.", "מוּטָּב", "שֶׁיִּזְכֶּה", "לְמִי", "שֶׁעָבַר", "עָלָיו", "הַפַּיִיס", "שְׁנֵי", "פְעָמִים", "מִזֶּה", "שֶׁלֹּא", "עָבַר", "עָלָיו", "הַפַּיִיס", "אֶלָּא", "פַעַם", "אַחַת", "בִּלְבַד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution16.drop 64).take 3 = ["תַּלְמִידוֹי", "דְרִבִּי", "יוֹנָה"]) else
  if p = «rebbi-hilfai» then decide ((attribution16.drop 68).take 2 = ["רִבִּי", "חִילפַיי."]) else
  false

theorem criterion (n x : Nat) (q : test «rebbi-abun-b-rebbi-hiyya» n x) :
    (participant «rabbi-yonah» = true ∧
     participant «rebbi-hilfai» = true) ∧
    ((x=n-1 ↔ n=2)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (q : test «rebbi-abun-b-rebbi-hiyya» n x) (h : 2<n) :
    (participant «rabbi-yonah» = true ∧
     participant «rebbi-hilfai» = true) ∧
    (x<n-1 ∧ x+(n-1)=n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.LotteryRightNeighbor
