import VerifiedTalmud.Catalog
/-! 4:1:1. Limit the domain to the listed cases. The first two represent betrothal and waiting for levirate marriage. The remaining constructors denote the particular forbidden pairings in the second list. Within this mishna both consequences are withheld in every listed case. The same result is consistent with disjoint grounds. -/
namespace Talmud.TwoGroundsForTheSameSotahOutcome
open Catalog

def words : List String := ["משנה:", "אֲרוּסָה", "וְשׁוֹמֶרֶת", "יָבָם", "לֹא", "שׁוֹתָה", "וְלֹא", "נוֹטֶלֶת", "כְּתוּבָּה", "שֶׁנֶּאֱמַר", "אֲשֶׁר", "תִּשְׂתֶּה", "אִשָּׁה", "תַּחַת", "אִישָׁהּ", "פְּרָט", "לַאֲרוּסָה", "וְשׁוֹמֶרֶת", "יָבָם.", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל", "בַּת", "יִשְׂרָאֵל", "לְמַמְזֵר", "וּלְנָתִין", "לֹא", "שׁוֹתָה", "וְלֹא", "נוֹטֶלֶת", "כְּתוּבָּה."]

inductive CaseType where
  | betrothed | waiting | widow | divorcee | released | mamzeret | netina | israelite
  deriving DecidableEq
def incomplete : CaseType → Bool
  | .betrothed | .waiting => true
  | _ => false
def forbidden : CaseType → Bool
  | .betrothed | .waiting => false
  | _ => true
def outcomes (c : CaseType) := (!(incomplete c || forbidden c), !(incomplete c || forbidden c))

theorem textualCase (c : CaseType) :
    ((words.drop 1).take 8 = ["אֲרוּסָה", "וְשׁוֹמֶרֶת", "יָבָם", "לֹא", "שׁוֹתָה", "וְלֹא", "נוֹטֶלֶת", "כְּתוּבָּה"] ∧
     (words.drop 12).take 7 = ["אִשָּׁה", "תַּחַת", "אִישָׁהּ", "פְּרָט", "לַאֲרוּסָה", "וְשׁוֹמֶרֶת", "יָבָם."]) ∧
    (incomplete c = true ↔ c = .betrothed ∨ c = .waiting) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : CaseType) :
    ((words.drop 19).take 3 = ["אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל"] ∧
     (words.drop 22).take 4 = ["גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט"] ∧
     (words.drop 26).take 7 = ["מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל", "בַּת", "יִשְׂרָאֵל", "לְמַמְזֵר", "וּלְנָתִין"] ∧
     (words.drop 33).take 5 = ["לֹא", "שׁוֹתָה", "וְלֹא", "נוֹטֶלֶת", "כְּתוּבָּה."]) ∧
    (outcomes c = (false,false) ∧ incomplete c ≠ forbidden c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoGroundsForTheSameSotahOutcome
