import VerifiedTalmud.Catalog
/-! 4:7:4. Each pair places the borrower’s household first. Reversing the roles recovers the other report. The wedding day corresponds to the giving of Torah and the day of heartfelt joy to the building of the Temple. -/
namespace Talmud.BorrowingAndTheTwoDaysOfJoy
open Catalog

def words : List String := ["וּמֶה", "הָיוּ", "אוֹמְרוֹת.", "שָׂא", "נָא", "עֵינֶיךָ", "בָּחוּר", "וּרְאֵה", "מָה", "אַתְּ", "בוֹרֵר", "לָךְ.", "אַל", "תִּתֵּן", "עֵינֶיךָ", "בַּנּוֹאִי", "תֵּן", "עֵינֶיךָ", "בַּמִּשְׁפָּחָה", "כול׳.", "הָיְתָה", "בִּתּוֹ", "שֶׁלְמֶלְךְ", "שׁוֹאֶלֶת", "מִבִּתּוֹ", "שֶׁלְכֹּהֵן", "גָּדוֹל.", "בִּתּוֹ", "שֶׁלְכֹּהֵן", "גָּדוֹל", "שׁוֹאֶלֶת", "מִבִּתּוֹ", "שֶׁלְמֶלְךְ.", "הַכְּאוּרוֹת", "הָיוּ", "אוֹמְרוֹת.", "אַל", "תִּתֵּן", "עֵינֶיךָ", "(בַּנּוֹאִי)", "[בַּנּוֹי].", "וְהַנָּאוֹת", "הָיוּ", "אוֹמְרוֹת.", "תֵּן", "עֵינֶיךָ", "בַּמִּשְׁפָּחָה.", "וְכֵן", "הוּא", "אוֹמֵר", "צְאֶינָה", "וּרְאֶינָה", "בְּנוֹת", "צִיּוֹן", "בַּמֶּלֶךְ", "שְׁלֹמֹה", "בַּעֲטָרָה", "שֶׁעִיטְּרָה", "לּוֹ", "אִמּוֹ", "בְּיוֹם", "חֲתוּנָּתוֹ", "וּבְיוֹם", "שִׂמְחַת", "לִבּוֹ.", "בְּיוֹם", "חֲתוּנָּתוֹ", "זוֹ", "מַתַּן", "תּוֹרָה.", "וּבְיוֹם", "שִׂמְחַת", "לִבּוֹ", "זֶה", "בִּנְיַין", "בֵּית", "הַמִּקְדָּשׁ", "שֶׁיִיבָּנֶה", "בִּמְהֵרָה", "בְיָמֵינוּ."]

inductive Household where | king | priest deriving DecidableEq
abbrev loans := [(Household.king,Household.priest),(.priest,.king)]
inductive Event where | torah | temple deriving DecidableEq
abbrev days := (Event.torah,Event.temple)

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 55).take 1 = ["שְׁלֹמֹה"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     (words.drop 20).take 7 = ["הָיְתָה", "בִּתּוֹ", "שֶׁלְמֶלְךְ", "שׁוֹאֶלֶת", "מִבִּתּוֹ", "שֶׁלְכֹּהֵן", "גָּדוֹל."] ∧
     (words.drop 27).take 6 = ["בִּתּוֹ", "שֶׁלְכֹּהֵן", "גָּדוֹל", "שׁוֹאֶלֶת", "מִבִּתּוֹ", "שֶׁלְמֶלְךְ."]) ∧
    (loans.map Prod.swap = loans.reverse ∧ loans.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     (words.drop 54).take 2 = ["בַּמֶּלֶךְ", "שְׁלֹמֹה"] ∧
     (words.drop 65).take 5 = ["בְּיוֹם", "חֲתוּנָּתוֹ", "זוֹ", "מַתַּן", "תּוֹרָה."] ∧
     (words.drop 70).take 7 = ["וּבְיוֹם", "שִׂמְחַת", "לִבּוֹ", "זֶה", "בִּנְיַין", "בֵּית", "הַמִּקְדָּשׁ"]) ∧
    (days.1 = .torah ∧ days.2 = .temple ∧ days.1 ≠ days.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowingAndTheTwoDaysOfJoy
