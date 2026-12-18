import VerifiedTalmud.Catalog
/-! 7:3:6. Track acceptance of the stone comparison for blasphemy and the prophetic comparison for insolence. Neither is taken as ruling out the other. Swapping the two judgments preserves the existence of support. Check precisely when the ordered conclusions change. -/
namespace Talmud.TwoReadingsOfTheForehead
open Catalog

def words : List String := ["צִיץ.", "אִית", "דְּבָעֵי", "מֵימַר.", "עַל", "הַגּוֹדְפָנִים.", "אִית", "דְּבָעֵי", "מֵימַר.", "עַל", "עַזֵּי", "פָנִים.", "מָאן", "דְּאָמַר.", "עַל", "הַגּוֹדְפָנִין.", "נִיחָא.", "דִּכְתִיב", "וַתִּטְבַּע", "הָאֶבֶן", "בְּמִצְחוֹ.", "וּכָתִיב", "וְהָיָה", "עַל", "מִצְחוֹ", "תָּמִיד.", "מָאן", "דְּאָמַר.", "עַל", "עַזֵּי", "פָנִים.", "וּמֵצַח", "אִשָּׁה", "זוֹנָה", "הָיָה", "לָךְ."]

abbrev readings1864 (stone rebuke : Bool) := (stone, rebuke)

theorem textualCase (a b : Bool) :
    ((words.drop 4).take 2 = ["עַל", "הַגּוֹדְפָנִים."] ∧
     (words.drop 9).take 3 = ["עַל", "עַזֵּי", "פָנִים."]) ∧
    ((readings1864 a b = (true,false) ∨ readings1864 a b = (false,true)) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 18).take 3 = ["וַתִּטְבַּע", "הָאֶבֶן", "בְּמִצְחוֹ."] ∧
     (words.drop 31).take 5 = ["וּמֵצַח", "אִשָּׁה", "זוֹנָה", "הָיָה", "לָךְ."]) ∧
    (((a || b) = (b || a) ∧ readings1864 a b ≠ readings1864 b a) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoReadingsOfTheForehead
