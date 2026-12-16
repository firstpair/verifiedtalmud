import VerifiedTalmud.Catalog
/-! 3:2:1. Treat the cited fourth and third degrees as the terminal indices for these two regimes. The fourth degree lies inside only the longer sequence. Track the condition of each hand before immersion. The two regimes give different results precisely when only one hand starts impure. -/
namespace Talmud.DegreesAndHandsForSanctaAndHeave
open Catalog

def words : List String := ["משנה:", "כֵּלִים", "הַנִּגְמָרִים", "בְּטַהֲרָה", "צְרִיכִין", "טְבִילָה", "לַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה.", "הַכֶּלִי", "מְצָרֵף", "מַה", "שֶּׁבְּתוֹכוֹ", "לַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה.", "הָרְבִיעִי", "בַּקּוֹדֶשׁ", "פָּסוּל", "וְהַשְּׁלִישִׁי", "בַּתְּרוּמָה.", "וּבַתְּרוּמָה", "נִיטְמֵאת", "אַחַת", "מִיָּדָיו", "חֲבֶרְתָּהּ", "טְהוֹרָה.", "וּבַקּוֹדֶשׁ", "מַטְבִּיל", "שְׁתֵּיהֶן.", "וְהַיָּד", "מְטַמָּא", "אֶת", "חֲבֶרְתָּהּ", "בַּקּוֹדֶשׁ", "אֲבָל", "לֹא", "בַּתְּרוּמָה:"]

abbrev terminal1031 (sancta : Bool) : Nat := if sancta then 4 else 3
abbrev hands1031 (sancta left right : Bool) := (left || (sancta && right), right || (sancta && left))

theorem textualCase  :
    ((words.drop 18).take 5 = ["הָרְבִיעִי", "בַּקּוֹדֶשׁ", "פָּסוּל", "וְהַשְּׁלִישִׁי", "בַּתְּרוּמָה."]) ∧
    (terminal1031 true = terminal1031 false + 1 ∧ (∀ n : Nat, terminal1031 false < n ∧ n ≤ terminal1031 true ↔ n = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold terminal1031
  exact ⟨rfl, by intro n; simp <;> omega⟩

theorem consequence (l r : Bool) :
    ((words.drop 23).take 6 = ["וּבַתְּרוּמָה", "נִיטְמֵאת", "אַחַת", "מִיָּדָיו", "חֲבֶרְתָּהּ", "טְהוֹרָה."] ∧
     (words.drop 32).take 8 = ["וְהַיָּד", "מְטַמָּא", "אֶת", "חֲבֶרְתָּהּ", "בַּקּוֹדֶשׁ", "אֲבָל", "לֹא", "בַּתְּרוּמָה:"]) ∧
    (hands1031 true l r ≠ hands1031 false l r ↔ l ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.DegreesAndHandsForSanctaAndHeave
