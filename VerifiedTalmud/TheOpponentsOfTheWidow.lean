import VerifiedTalmud.Catalog
/-! 2:1:2. Divorce is treated as understood. The text switches to widowhood before asking who contests the claim. The heirs appear as the contestants. This identifies the opposing party without deciding the merits. -/
namespace Talmud.TheOpponentsOfTheWidow
open Catalog

def words : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁנִּתְאַלְמְנָה", "כול׳.", "נִיחָא", "שֶׁנִּתְגָּרְשָׁה.", "נִתְאַלְמְנָה.", "מִי", "עוֹרֵר.", "הַיּוֹרְשִין."]

abbrev challenge380 := words.drop 6

theorem textualCase  :
    ((words.drop 4).take 3 = ["נִיחָא", "שֶׁנִּתְגָּרְשָׁה.", "נִתְאַלְמְנָה."]) ∧
    (words[5]? = some "שֶׁנִּתְגָּרְשָׁה." ∧ challenge380.head? = some "נִתְאַלְמְנָה.") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["מִי", "עוֹרֵר.", "הַיּוֹרְשִין."]) ∧
    (challenge380.drop 1 = ["מִי","עוֹרֵר.","הַיּוֹרְשִין."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOpponentsOfTheWidow
