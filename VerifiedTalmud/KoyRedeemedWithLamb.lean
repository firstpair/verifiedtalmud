import VerifiedTalmud.Catalog
/-! 2:6:3. With a lamb. Bears proof. -/
namespace Talmud.KoyRedeemedWithLamb
open Catalog

def words : List String := ["פָּדוּי", "בְּכוֹי", "חוֹזֵר", "וּפוֹדֶה", "בְשֶׂה.", "לְפִיכָךְ", "אִם", "מֵת", "אֶחָד", "מֵהֶן", "הַמּוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "הָרְאָיָה."]

abbrev proof4486 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["פָּדוּי", "בְּכוֹי", "חוֹזֵר", "וּפוֹדֶה", "בְשֶׂה."]) ∧
    (proof4486 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["הַמּוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "הָרְאָיָה."]) ∧
    (proof4486 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KoyRedeemedWithLamb
