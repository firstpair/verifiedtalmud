import VerifiedTalmud.Catalog
/-! 11:7:1. Use the mishna’s technical categories. The exception speaks expressly about the ketubah, so this test leaves the three other interests open. Group the enumerated pairings by their common ketubah ruling. The earlier qualification about known status has no effect on either group. -/
namespace Talmud.KnowledgeAtMarriageAndTheKetubahClaim
open Catalog

def words : List String := ["משנה:", "הַיְּתוֹמָה", "וְהַשְּׁנִיָיה", "וְהָאַיְילוֹנִית", "אֵין", "לָהֶן", "כְּתוּבָּה", "וְלֹא", "פֵירוֹת", "וְלֹא", "מְזוֹנוֹת", "וְלֹא", "בְלָאוֹת.", "וְאִם", "מִתְּחִילָּה", "נְשָׂאָהּ", "לְשֵׁם", "אַיְילוֹנִית", "יֵשׁ", "לָהּ", "כְתוּבָּה.", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל", "בַּת", "יִשְׂרָאֵל", "לְנָתִין", "וּלְמַמְזֵר", "יֵשׁ", "לָהֶן", "כְּתוּבָּה."]

inductive Case1080 where
  | orphan | secondary | aylonit | finalList
  deriving DecidableEq
open Case1080
def claim1080 (known : Bool) : Case1080 → Bool
  | orphan | secondary => false
  | aylonit => known
  | finalList => true

theorem textualCase (c : Case1080) :
    ((words.drop 1).take 20 = ["הַיְּתוֹמָה", "וְהַשְּׁנִיָיה", "וְהָאַיְילוֹנִית", "אֵין", "לָהֶן", "כְּתוּבָּה", "וְלֹא", "פֵירוֹת", "וְלֹא", "מְזוֹנוֹת", "וְלֹא", "בְלָאוֹת.", "וְאִם", "מִתְּחִילָּה", "נְשָׂאָהּ", "לְשֵׁם", "אַיְילוֹנִית", "יֵשׁ", "לָהּ", "כְתוּבָּה."]) ∧
    (claim1080 true c ≠ claim1080 false c ↔ c = aylonit) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    ((words.drop 21).take 17 = ["אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל", "בַּת", "יִשְׂרָאֵל", "לְנָתִין", "וּלְמַמְזֵר", "יֵשׁ", "לָהֶן", "כְּתוּבָּה."]) ∧
    (claim1080 k finalList = true ∧ claim1080 k secondary = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KnowledgeAtMarriageAndTheKetubahClaim
