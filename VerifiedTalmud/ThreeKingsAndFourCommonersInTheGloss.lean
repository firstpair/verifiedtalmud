import VerifiedTalmud.Catalog
/-! 10:2:2. Index the three kings first and the four private persons second. The predicate stands for the gloss’s characterization, without adjudicating the preceding dispute about Manasseh. Treat all as universal over the specified roster. This tests the scope of the wording only. -/
namespace Talmud.ThreeKingsAndFourCommonersInTheGloss
open Catalog

def words : List String := ["הלכה:", "שְׁלשָׁה", "מְלָכִים", "וְאַרְבָּעָה", "הֶדְיוֹטוֹת", "כול׳.", "וְכוּלְּהֶם", "חִידְּשׁוּ", "עֲבֵירוּת."]

abbrev all1173 (p : Nat → Prop) := ∀ i, i < 7 → p i

theorem textualCase (p : Nat → Prop) :
    ((words.drop 1).take 8 = ["שְׁלשָׁה", "מְלָכִים", "וְאַרְבָּעָה", "הֶדְיוֹטוֹת", "כול׳.", "וְכוּלְּהֶם", "חִידְּשׁוּ", "עֲבֵירוּת."]) ∧
    (all1173 p ↔ (∀ i, i < 3 → p i) ∧ (∀ i, 3 ≤ i → i < 7 → p i)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i _ hi => h i hi⟩
  · intro h i hi
    by_cases k : i < 3
    · exact h.1 i k
    · exact h.2 i (by omega) hi

theorem consequence (p : Nat → Prop) (i : Nat) :
    ((words.drop 6).take 3 = ["וְכוּלְּהֶם", "חִידְּשׁוּ", "עֲבֵירוּת."]) ∧
    (i < 7 → ¬ p i → ¬ all1173 p) := by
  refine ⟨by decide, ?_⟩
  intro hi hno h
  exact hno (h i hi)

end Talmud.ThreeKingsAndFourCommonersInTheGloss
