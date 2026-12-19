import VerifiedTalmud.Catalog
/-! 8:5:5. The first view looks beyond the payment in the fourth year. Restrict the question to the first use at issue in the vineyard exemption. The rabbis of Caesarea invoke the verse’s fourth year. The two accounts are rival selections, with no difference about a year outside this pair. -/
namespace Talmud.WhichYearForTheVineyard
open Catalog

def words : List String := ["אֵימָתַי", "הוּא", "מְחַלְלוֹ.", "בָּרְבִיעִית", "וּבַחֲמִישִּׁית.", "מִסְתַּבְּרָא", "בַחֲמִישִּׁית.", "אֲבָל", "בָּרְבִיעִית", "דָּמִים", "הוּא", "חַיָיב", "לוֹ.", "וְרַבָּנִין", "דְּקַיְסָרִין", "אָמְרִין.", "לֹא", "מִסְתַּבְּרָא", "אֶלָּא", "בָּרְבִיעִית.", "דִּכְתִיב", "וּבַשָּׁנָה", "הָרְבִיעִית", "יִהְיֶה", "כָּל", "פִּרְיוֹ", "קוֹדֶשׁ", "הִילּוּלִים", "לַיי."]

def year (caesarea : Bool) := if caesarea then 4 else 5

theorem textualCase  :
    ((words.drop 0).take 3 = ["אֵימָתַי", "הוּא", "מְחַלְלוֹ."] ∧
     (words.drop 3).take 2 = ["בָּרְבִיעִית", "וּבַחֲמִישִּׁית."] ∧
     (words.drop 5).take 2 = ["מִסְתַּבְּרָא", "בַחֲמִישִּׁית."] ∧
     (words.drop 7).take 6 = ["אֲבָל", "בָּרְבִיעִית", "דָּמִים", "הוּא", "חַיָיב", "לוֹ."]) ∧
    (year false = 5 ∧ year false = year true + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 13).take 3 = ["וְרַבָּנִין", "דְּקַיְסָרִין", "אָמְרִין."] ∧
     (words.drop 16).take 4 = ["לֹא", "מִסְתַּבְּרָא", "אֶלָּא", "בָּרְבִיעִית."] ∧
     (words.drop 21).take 6 = ["וּבַשָּׁנָה", "הָרְבִיעִית", "יִהְיֶה", "כָּל", "פִּרְיוֹ", "קוֹדֶשׁ"]) ∧
    (¬ ((year true = n) ↔ (year false = n)) ↔ n = 4 ∨ n = 5) := by
  refine ⟨by decide, ?_⟩
  simp [year]
  <;> omega

end Talmud.WhichYearForTheVineyard
