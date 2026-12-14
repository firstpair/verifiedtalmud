import VerifiedTalmud.Catalog
/-! 3:7:1. Count the words for “I and my household” after normalization of terminal punctuation. Locate both openings of the repeated phrase and check that the citation of Moses precedes the congregational response. -/
namespace Talmud.MosesCitationInConfession
open Catalog

def words : List String := ["משנה:", "בָּא", "לוֹ", "אֵצֶל", "פָּרוֹ", "וּפָרוֹ", "הָיָה", "עוֹמֵד", "בֵּין", "הָאוּלָם", "וְלַמִּזְבֵּחַ", "רֹאשׁוֹ", "לַדָּרוֹם", "וּפָנָיו", "לַמַּעֲרָב", "הַכֹּהֵן", "עוֹמֵד", "בַּמִּזְרָח", "וּפָנָיו", "לַמַּעֲרָב.", "סָמַךְ", "שְׁתֵּי", "יָדָיו", "עָלָיו", "וְנִתְוַדֶּה", "וְכָךְ", "הָיָה", "אוֹמֵר", "אָנָּא", "הַשֵּׁם", "עָוִיתִי", "פָּשַׁעְתִּי", "חָטָאתִי", "לְפָנֶיךָ", "אֲנִי", "וּבֵיתִי.", "אָנָּא", "הַשֵּׁם", "כַּפֶּר", "נָא", "לָעֲוֹנוֹת", "וְלַפְּשָׁעִים", "וְלַחֲטָאִים", "שֶׁעָוִיתִי", "וְשֶׁפָּשַׁעְתִּי", "וְשֶׁחָטָאתִי", "לְפָנֶיךָ", "אֲנִי", "וּבֵיתִי", "כַּכָּתוּב", "בְּתוֹרַת", "משֶׁה", "עַבְדֶּךָ", "כִּי", "בַיּוֹם", "הַזֶּה", "יְכַפֵּר", "עֲלֵיכֶם", "וגו׳:", "וְהֵן", "עוֹנִין", "אַחֲרָיו", "בָּרוּךְ", "שֵׁם", "כְּבוֹד", "מַלְכוּתוֹ", "לְעוֹלָם", "וָעֶד:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 47).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 51).take 1 = ["משֶׁה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 30).take 6 = ["עָוִיתִי", "פָּשַׁעְתִּי", "חָטָאתִי", "לְפָנֶיךָ", "אֲנִי", "וּבֵיתִי."] ∧
     (words.drop 45).take 4 = ["וְשֶׁחָטָאתִי", "לְפָנֶיךָ", "אֲנִי", "וּבֵיתִי"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 49).take 4 = ["כַּכָּתוּב", "בְּתוֹרַת", "משֶׁה", "עַבְדֶּךָ"] ∧
     (words.drop 59).take 3 = ["וְהֵן", "עוֹנִין", "אַחֲרָיו"]) ∧
    (hits = [34, 47] ∧ 47 + 2 = 49 ∧ 49 < 59) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesCitationInConfession
