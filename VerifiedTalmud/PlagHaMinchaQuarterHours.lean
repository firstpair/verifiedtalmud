import VerifiedTalmud.Catalog
/-! 4:1:17. Eleven hours minus a quarter, counted in quarter hours of the day: 44 less 1. Assumption: the short Minḥah runs from nine and a half hours (38 quarters) to the end of the day (48); its midpoint is 43 quarters, the stated time. -/
namespace Talmud.PlagHaMinchaQuarterHours
open Catalog

def words : List String := ["וְכַמָּה", "הוּא", "פְּלָג", "הַמִּנְחָה", "אַחַת", "עֶשְׂרֵה", "שָׁעוֹת", "חָסֵר", "רְבִיעַ."]

abbrev plag (startQ endQ : Nat) : Nat := startQ + (endQ - startQ) / 2
abbrev quarterHours (hours quarters : Nat) : Nat := hours * 4 - quarters

theorem textualCase  :
    ((words.drop 4).take 4 = ["אַחַת", "עֶשְׂרֵה", "שָׁעוֹת", "חָסֵר"]) ∧
    (quarterHours 11 1 = 43) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 4 = ["וְכַמָּה", "הוּא", "פְּלָג", "הַמִּנְחָה"]) ∧
    (plag 38 48 = 43 ∧ plag 38 48 = quarterHours 11 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlagHaMinchaQuarterHours
