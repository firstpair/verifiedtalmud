import VerifiedTalmud.Catalog
/-! 8:4:2. Read the place where the priests walk as specifying the strip between horns. The unit is a whole cubit. This leaves fractional lengths open. -/
namespace Talmud.ThePriestlyWalkAtTheAltarRim
open Catalog

def words : List String := ["הלכה:", "אֵי", "זֶהוּ", "כַּרְכּוֹב", "הַמִּזְבֵּחַ.", "אַמָּה", "בֵין", "קֶרֶן", "לַקֶּרֶן.", "מְקוֹם", "הִילּוּךְ", "רַגְלֵי", "הַכֹּהֲנִים."]

abbrev rim1196 (betweenHorns walkway : Bool) (cubits : Nat) := betweenHorns = true ∧ walkway = true ∧ cubits = 1

theorem textualCase (b w : Bool) :
    ((words.drop 1).take 12 = ["אֵי", "זֶהוּ", "כַּרְכּוֹב", "הַמִּזְבֵּחַ.", "אַמָּה", "בֵין", "קֶרֶן", "לַקֶּרֶן.", "מְקוֹם", "הִילּוּךְ", "רַגְלֵי", "הַכֹּהֲנִים."]) ∧
    (rim1196 b w 1 ↔ (b && w) = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 5).take 8 = ["אַמָּה", "בֵין", "קֶרֶן", "לַקֶּרֶן.", "מְקוֹם", "הִילּוּךְ", "רַגְלֵי", "הַכֹּהֲנִים."]) ∧
    (rim1196 true true (a+b) → a = 0 ∨ b = 0) := by
  refine ⟨by decide, ?_⟩
  unfold rim1196; omega

end Talmud.ThePriestlyWalkAtTheAltarRim
