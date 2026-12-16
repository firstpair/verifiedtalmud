import VerifiedTalmud.Catalog
/-! 4:10:1. Compare only the two declarations in this mishna. The first coordinate is proof about the wife and the second separate proof about the children. Assume evidence about the wife has been furnished. The remaining variable indicates separate evidence about the children. -/
namespace Talmud.ProofOfFamilyAfterAnOverseasMarriage
open Catalog

def words : List String := ["משנה:", "אִשָּׁה", "נָשָׂאתִי", "בִּמְדִינַת", "הַיָּם", "הֲרֵי", "הִיא", "זוֹ", "וְאֵילּוּ", "בָנֶיהָ", "מֵבִיא", "רְאָיָה", "עַל", "הָאִשָּׁה", "וְאֵינוֹ", "צָרִיךְ", "לְהָבִיא", "רְאָיָה", "עַל", "בָּנֶיהָ.", "מֵתָה", "וְאֵילּוּ", "בָנֶיהָ", "צָרִיךְ", "לְהָבִיא", "רְאָיָה", "עַל", "הָאִשָּׁה", "וְעַל", "הַבָּנִים."]

abbrev proofs1090 (died : Bool) := (true, died)

theorem textualCase (d : Bool) :
    ((words.drop 1).take 19 = ["אִשָּׁה", "נָשָׂאתִי", "בִּמְדִינַת", "הַיָּם", "הֲרֵי", "הִיא", "זוֹ", "וְאֵילּוּ", "בָנֶיהָ", "מֵבִיא", "רְאָיָה", "עַל", "הָאִשָּׁה", "וְאֵינוֹ", "צָרִיךְ", "לְהָבִיא", "רְאָיָה", "עַל", "בָּנֶיהָ."] ∧
     (words.drop 20).take 10 = ["מֵתָה", "וְאֵילּוּ", "בָנֶיהָ", "צָרִיךְ", "לְהָבִיא", "רְאָיָה", "עַל", "הָאִשָּׁה", "וְעַל", "הַבָּנִים."]) ∧
    ((proofs1090 d).1 = true ∧ (proofs1090 d).1 = (proofs1090 (!d)).1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d supplied : Bool) :
    ((words.drop 20).take 10 = ["מֵתָה", "וְאֵילּוּ", "בָנֶיהָ", "צָרִיךְ", "לְהָבִיא", "רְאָיָה", "עַל", "הָאִשָּׁה", "וְעַל", "הַבָּנִים."]) ∧
    (((proofs1090 d).2 = true ∧ supplied = false) ↔ d = true ∧ supplied = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases supplied <;> decide

end Talmud.ProofOfFamilyAfterAnOverseasMarriage
