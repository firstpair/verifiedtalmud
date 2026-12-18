import VerifiedTalmud.Catalog
/-! 7:1:10. Three pairs. Eggs of milk bud. -/
namespace Talmud.NamesOfHerbs
open Catalog

def words : List String := ["הַסִּיאָה", "צִתְּרָה.", "אֵזוֹב", "אֵיזוֹבָא.", "קוֹרְנִית", "קוֹרְנִיתָא.", "מַהוּ", "חַלְבִּיצִין", "בֵּיצֵי", "נֵץ", "חָלָב."]

abbrev herbs2598 : List (String × String) := [("הסיאה","ṣatra"),("אזוב","esoba"),("קורנית","qornita")]

theorem textualCase  :
    ((words.drop 0).take 6 = ["הַסִּיאָה", "צִתְּרָה.", "אֵזוֹב", "אֵיזוֹבָא.", "קוֹרְנִית", "קוֹרְנִיתָא."]) ∧
    (herbs2598.length = 3 ∧ herbs2598.lookup "אזוב" = some "esoba") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["מַהוּ", "חַלְבִּיצִין", "בֵּיצֵי", "נֵץ", "חָלָב."]) ∧
    (herbs2598.lookup "חלביצין" = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamesOfHerbs
