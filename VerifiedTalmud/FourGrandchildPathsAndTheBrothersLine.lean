import VerifiedTalmud.Catalog
/-! 8:1:6. Read each kinship phrase from ancestor to descendant. The first example is a daughter’s son. The four paths establish inclusion without deciding priority among heirs. Start with a brother. The Hebrew בני בנות אחים gives sons of brothers’ daughters. The English reverses the last two generations. Test the explicit Hebrew examples only. -/
namespace Talmud.FourGrandchildPathsAndTheBrothersLine
open Catalog

def words : List String := ["בֵּן.", "אֵין", "לִי", "אֶלָּא", "בֵן.", "בֶּן", "בַּת", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "בֵּן.", "מִכָּל", "מָקוֹם.", "בַּת.", "אֵין", "לִי", "אֶלָּא", "בַת.", "בֶּן", "בַּת", "בַּת", "בֵּן", "בַּת", "בַּת", "בֶּן", "בֵּן", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "בַּת.", "מִכָּל", "מָקוֹם.", "אָחִים.", "אֵין", "לִי", "אֶלָּא", "אַחִים.", "בְּנֵי", "אַחִים", "בְּנוֹת", "אַחִים", "בְּנֵי", "בְנוֹת", "אַחִים", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "לִשְׁאֵרוֹ", "הַקָּרוֹב.", "מִכָּל", "מָקוֹם."]

inductive Child1772 where | son | daughter deriving DecidableEq
open Child1772
abbrev paths1772 : List (List Child1772) := [[daughter,son],[son,daughter],[daughter,daughter],[son,son]]
abbrev collateral1772 : List (List Child1772) := [[son],[daughter],[daughter,son]]

theorem textualCase (a b : Child1772) :
    ((words.drop 5).take 3 = ["בֶּן", "בַּת", "מְנַיִין."] ∧
     (words.drop 18).take 9 = ["בֶּן", "בַּת", "בַּת", "בֵּן", "בַּת", "בַּת", "בֶּן", "בֵּן", "מְנַיִין."] ∧
     (words.drop 27).take 5 = ["תַּלְמוּד", "לוֹמַר", "בַּת.", "מִכָּל", "מָקוֹם."]) ∧
    ([a,b] ∈ paths1772 ∧ paths1772.Nodup) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Child1772) :
    ((words.drop 37).take 8 = ["בְּנֵי", "אַחִים", "בְּנוֹת", "אַחִים", "בְּנֵי", "בְנוֹת", "אַחִים", "מְנַיִין."] ∧
     (words.drop 47).take 4 = ["לִשְׁאֵרוֹ", "הַקָּרוֹב.", "מִכָּל", "מָקוֹם."]) ∧
    ([a,b] ∈ collateral1772 ↔ a = daughter ∧ b = son) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FourGrandchildPathsAndTheBrothersLine
