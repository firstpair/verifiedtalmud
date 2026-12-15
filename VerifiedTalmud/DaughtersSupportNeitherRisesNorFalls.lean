import VerifiedTalmud.Catalog
/-! 12:1:3. If he caused the delay he pays the high rate; if she did, the low rate. He supports her for the first five years either way. Whoever caused it, he pays the low rate: the daughter’s support neither rises nor falls. -/
namespace Talmud.DaughtersSupportNeitherRisesNorFalls
open Catalog

def words : List String := ["תַּנֵּי.", "זָנָהּ", "חָמֵשׁ", "שָׁנִים", "הָרִאשׁוֹנִים", "בֵּין", "בְּיוֹקֶר", "בֵּין", "בְּזוֹל.", "הָיוּ", "בְיוֹקֶר", "וְהֵזִילוּ.", "אִם", "הוּא", "גְרִים", "נוֹתֵן", "בְּיוֹקֶר.", "וְאִם", "הִיא", "גָרְמָה", "נוֹתֵן", "בְּזוֹל.", "הָיוּ", "בְזוֹל", "וְהוֹקִירוּ.", "בֵּין", "שֶׁהוּא", "גָרַם", "בֵּין", "שֶׁהִיא", "גָרְמָה", "נוֹתְנִין", "בְּזוֹל.", "הָדָא", "הִיא.", "הַבַּת", "לֹא", "עוֹלָה", "וְלֹא", "יוֹרֶדֶת."]

abbrev rateFromHigh (heCaused : Bool) (high low : Nat) : Nat := if heCaused then high else low
abbrev rateFromLow (low high : Nat) : Nat := min low high

theorem textualCase (h l : Nat) :
    ((words.drop 12).take 5 = ["אִם", "הוּא", "גְרִים", "נוֹתֵן", "בְּיוֹקֶר."]) ∧
    (rateFromHigh true h l = h ∧ rateFromHigh false h l = l) := by
  refine ⟨by decide, ?_⟩
  simp [rateFromHigh]

theorem consequence (l h : Nat) :
    ((words.drop 25).take 8 = ["בֵּין", "שֶׁהוּא", "גָרַם", "בֵּין", "שֶׁהִיא", "גָרְמָה", "נוֹתְנִין", "בְּזוֹל."]) ∧
    (l ≤ h → rateFromLow l h = l) := by
  refine ⟨by decide, ?_⟩
  intro hlh; simp [rateFromLow, Nat.min_eq_left hlh]

end Talmud.DaughtersSupportNeitherRisesNorFalls
