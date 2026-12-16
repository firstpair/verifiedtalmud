import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:1:2. Project the quotation onto the three groups singled out for discussion. Its additional categories are outside this comparison. Count earlier labels from one in the cited seventh year. This establishes no absolute date or elapsed number of full years. -/
namespace Talmud.TheSeventhYearAndTheThreeReturningGroups
open Catalog

def words : List String := ["הלכה:", "עֲשָׂרָה", "יוֹחֲסִין", "עָלוּ", "מִבָּבֶל", "כול׳.", "כַּהֲנֵי", "לְוִיֵּי", "וְיִשְׂרְאֵלֵי.", "עַל", "שֵׁם", "וַיַּעֲלוּ", "מִבְּנֵי", "יִשְׂרָאֵל", "וּמִן", "הַכֹּהֲנִים", "וְהַלְוִיִּם", "וְהַמְשָׁרְתִים", "וְהַשּׁוֹעֲרִים", "וְהַנְּתִינִים", "אֶל", "יְרוּשָׁלָםִ", "בִּשְׁנַת", "שֶׁבַע", "לְאַרְתַּחְשַׁשְׂתְּא", "הַמֶּלֶךְ."]

inductive Group1089 where
  | priests | levites | israel
  deriving DecidableEq
open Group1089
abbrev local1089 := [priests, levites, israel]
abbrev verse1089 := [israel, priests, levites]

def inPassage (p : Person) : Bool :=
  if p = «artaxerxes» then decide ((words.drop 24).take 1 = ["לְאַרְתַּחְשַׁשְׂתְּא"]) else
  false

theorem textualCase (g : Group1089) :
    (inPassage «artaxerxes» = true ∧
     (words.drop 6).take 3 = ["כַּהֲנֵי", "לְוִיֵּי", "וְיִשְׂרְאֵלֵי."] ∧
     (words.drop 11).take 6 = ["וַיַּעֲלוּ", "מִבְּנֵי", "יִשְׂרָאֵל", "וּמִן", "הַכֹּהֲנִים", "וְהַלְוִיִּם"]) ∧
    ((g ∈ local1089 ↔ g ∈ verse1089) ∧ local1089 ≠ verse1089) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (y : Nat) :
    (inPassage «artaxerxes» = true ∧
     (words.drop 20).take 6 = ["אֶל", "יְרוּשָׁלָםִ", "בִּשְׁנַת", "שֶׁבַע", "לְאַרְתַּחְשַׁשְׂתְּא", "הַמֶּלֶךְ."]) ∧
    (1 ≤ y ∧ y < 7 ↔ 1 ≤ y ∧ y ≤ 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheSeventhYearAndTheThreeReturningGroups
