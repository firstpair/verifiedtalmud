import VerifiedTalmud.Catalog
/-! 6:4:6. Read four as a minimum amount of clear space. Count whole handbreadths and leave the other requirements fixed. Subtract an obstruction from the measured span in the same units. The test concerns only this necessary space condition. -/
namespace Talmud.FourHandbreadthsAtTheCorner
open Catalog

def words : List String := ["וְהוּא", "שֶׁיְּהֵא", "בְקֶרֶן", "זָוִית", "אַרְבָּעָה", "טְפָחִים", "כְּדֵי", "מָקוֹם."]

abbrev enough1096 (clear : Nat) := 4 ≤ clear

theorem textualCase (w : Nat) :
    ((words.drop 0).take 8 = ["וְהוּא", "שֶׁיְּהֵא", "בְקֶרֶן", "זָוִית", "אַרְבָּעָה", "טְפָחִים", "כְּדֵי", "מָקוֹם."]) ∧
    (¬ enough1096 w ∧ enough1096 (w+1) ↔ w = 3) := by
  refine ⟨by decide, ?_⟩
  unfold enough1096
  omega

theorem consequence (span used : Nat) :
    ((words.drop 2).take 6 = ["בְקֶרֶן", "זָוִית", "אַרְבָּעָה", "טְפָחִים", "כְּדֵי", "מָקוֹם."]) ∧
    (enough1096 (span - used) ↔ used + 4 ≤ span) := by
  refine ⟨by decide, ?_⟩
  unfold enough1096
  omega

end Talmud.FourHandbreadthsAtTheCorner
