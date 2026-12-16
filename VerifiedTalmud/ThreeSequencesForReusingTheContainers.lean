import VerifiedTalmud.Catalog
/-! 2:4:6. Record only the listed sequences, starting after the first user’s filling. Brine and fish sauce each precede direct reuse. In the water case another water filling intervenes. Both stated paths end in wine. They differ only in the intermediate fish product, and each product itself permits the direct route. -/
namespace Talmud.ThreeSequencesForReusingTheContainers
open Catalog

def words : List String := ["כָּנַס", "הַגּוֹי", "לְתוֹכָן", "מַיִם", "יִשְׂרָאֵל", "כּוֹנֵס", "לְתוֹכָן", "מַיִם", "וְחוֹזֵר", "וְכוֹנֵס", "לְתוֹכוֹ", "יַיִן", "וְאֵינוֹ", "חוּשֵׁשׁ.", "כָּנַס", "הַגּוֹי", "לְתוֹכוֹ", "צִיר", "אוֹ", "מוּרִיֵיס", "יִשְׂרָאֵל", "כּוֹנֵס", "לְתוֹכָן", "יַיִן.", "כָּנַס", "הַגּוֹי", "לְתוֹכָן", "יַיִן", "יִשְׂרָאֵל", "כּוֹנֵס", "לְתוֹכָן", "צִיר", "אוֹ", "מוּרִיֵיס", "וְחוֹזֵר", "וְכוֹנֵס", "לְתוֹכָן", "יַיִן", "וְאֵינוֹ", "חוּשֵׁשׁ."]

inductive Fill990 where
  | water | brine | sauce | wine
  deriving DecidableEq
open Fill990
abbrev routes990 : Fill990 → List (List Fill990)
  | water => [[water, wine]]
  | brine | sauce => [[wine]]
  | wine => [[brine, wine], [sauce, wine]]

theorem textualCase (f : Fill990) :
    ((words.drop 0).take 4 = ["כָּנַס", "הַגּוֹי", "לְתוֹכָן", "מַיִם"] ∧
     (words.drop 14).take 10 = ["כָּנַס", "הַגּוֹי", "לְתוֹכוֹ", "צִיר", "אוֹ", "מוּרִיֵיס", "יִשְׂרָאֵל", "כּוֹנֵס", "לְתוֹכָן", "יַיִן."]) ∧
    ([wine] ∈ routes990 f ↔ f = brine ∨ f = sauce) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Fill990) :
    ((words.drop 24).take 16 = ["כָּנַס", "הַגּוֹי", "לְתוֹכָן", "יַיִן", "יִשְׂרָאֵל", "כּוֹנֵס", "לְתוֹכָן", "צִיר", "אוֹ", "מוּרִיֵיס", "וְחוֹזֵר", "וְכוֹנֵס", "לְתוֹכָן", "יַיִן", "וְאֵינוֹ", "חוּשֵׁשׁ."]) ∧
    ([f, wine] ∈ routes990 wine ↔ [wine] ∈ routes990 f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeSequencesForReusingTheContainers
