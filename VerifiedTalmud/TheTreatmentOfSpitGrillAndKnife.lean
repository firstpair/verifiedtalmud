import VerifiedTalmud.Catalog
/-! 5:15:1. The mishna first distinguishes immersion, boiling and heating in fire. In its named kitchen examples the spit and grill are assigned to heating in fire. The final clause assigns rubbing to the kitchen knife. This classification is restricted to these three named examples. -/
namespace Talmud.TheTreatmentOfSpitGrillAndKnife
open Catalog

def words : List String := ["משנה:", "הַלּוֹקֵחַ", "כְּלֵי", "תַשְׁמִישׁ", "מִן", "הַגּוֹי", "אֶת", "שֶׁדַּרְכּוֹ", "לְהַטְבִּיל", "יַטְבִּיל", "לְהַגְעִיל", "יַגְעִיל.", "לְלַבֵּן", "בָּאוּר", "יְלַבֵּן.", "הַשְּׁפוּד", "וְהָאֶסְכָלָה", "מְלַבְּנָן", "בָּאוּר", "וְהַסַּכִּין", "שָׁפָהּ", "וְהִיא", "טְהוֹרָה:"]

inductive Item994 where
  | spit | grill | kitchenKnife
  deriving DecidableEq
open Item994
abbrev treatment994 : Item994 → String
  | spit | grill => "heat"
  | kitchenKnife => "rub"

theorem textualCase (u : Item994) :
    ((words.drop 6).take 6 = ["אֶת", "שֶׁדַּרְכּוֹ", "לְהַטְבִּיל", "יַטְבִּיל", "לְהַגְעִיל", "יַגְעִיל."] ∧
     (words.drop 12).take 3 = ["לְלַבֵּן", "בָּאוּר", "יְלַבֵּן."] ∧
     (words.drop 15).take 4 = ["הַשְּׁפוּד", "וְהָאֶסְכָלָה", "מְלַבְּנָן", "בָּאוּר"]) ∧
    (treatment994 u = "heat" ↔ u = spit ∨ u = grill) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Item994) :
    ((words.drop 19).take 4 = ["וְהַסַּכִּין", "שָׁפָהּ", "וְהִיא", "טְהוֹרָה:"]) ∧
    (treatment994 u ≠ treatment994 grill ↔ u = kitchenKnife) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheTreatmentOfSpitGrillAndKnife
