import VerifiedTalmud.Catalog
/-! 15:4:1. Restrict this comparison to the stated order after remarriage with one supporting witness and one or two objectors. Distinguish the explicit permission to marry in the two-to-one case from the decision to let a marriage stand in the one-to-one case. Leave a tie before marriage open. -/
namespace Talmud.AContradictionAfterRemarriage
open Catalog

def words : List String := ["משנה:", "הַכֹּל", "נֶאֱמָנִים", "לְהַעִידָהּ", "חוּץ", "מֵחֲמוֹתָהּ", "וּבַת", "חֲמוֹתָהּ", "וְצָרָתָהּ", "וִיבִמְתָּהּ", "וּבַת", "בַּעֲלָהּ.", "מַה", "בֵין", "גֵּט", "לְמִיתָה", "שֶׁהַכְּתָב", "מוֹכִיחַ.", "עֵד", "אֶחָד", "אוֹמֵר", "מֵת", "וְנִשֵּׂאת.", "וּבָא", "אַחֵר", "וְאָמַר", "לֹא", "מֵת", "הֲרֵי", "זוֹ", "לֹא", "תֵצֵא.", "עֵד", "אוֹמֵר", "מֵת", "וּשְׁנַיִם", "אוֹמְרִין", "לֹא", "מֵת", "אַף", "עַל", "פִּי", "שֶׁנִּשֵּׂאת", "תֵּצֵא.", "שְׁנַיִם", "אוֹמְרִים", "מֵת", "וְעֵד", "אֶחָד", "אוֹמֵר", "לֹא", "מֵת", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "נִשֵּׂאת", "תִּינָּשֵׂא."]

abbrev stay1857 (yesCount noCount : Nat) := noCount ≤ yesCount

theorem textualCase  :
    ((words.drop 18).take 14 = ["עֵד", "אֶחָד", "אוֹמֵר", "מֵת", "וְנִשֵּׂאת.", "וּבָא", "אַחֵר", "וְאָמַר", "לֹא", "מֵת", "הֲרֵי", "זוֹ", "לֹא", "תֵצֵא."] ∧
     (words.drop 32).take 12 = ["עֵד", "אוֹמֵר", "מֵת", "וּשְׁנַיִם", "אוֹמְרִין", "לֹא", "מֵת", "אַף", "עַל", "פִּי", "שֶׁנִּשֵּׂאת", "תֵּצֵא."]) ∧
    (∀ n : Nat, 1 ≤ n → n ≤ 2 → (stay1857 1 n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold stay1857
  omega

theorem consequence  :
    ((words.drop 44).take 14 = ["שְׁנַיִם", "אוֹמְרִים", "מֵת", "וְעֵד", "אֶחָד", "אוֹמֵר", "לֹא", "מֵת", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "נִשֵּׂאת", "תִּינָּשֵׂא."]) ∧
    ([(1,1),(1,2),(2,1)].filter (fun p : Nat × Nat => decide (p.2 < p.1)) = [(2,1)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AContradictionAfterRemarriage
