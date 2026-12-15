import VerifiedTalmud.Catalog
/-! 9:1:5. Measure maturity in equal units. This threshold alone does not guarantee effective separation. Attachment does not itself preclude sanctity. Compare a third with the preceding unit on a positive scale divisible by three. -/
namespace Talmud.StandingCropsBeforeOneThird
open Catalog

def words : List String := ["הָדָא", "אָמְרָה", "שֶׁהַקְּדוּשָׁה", "חָלָה", "עָלֶיהָ", "כֶּשֶׁהוּא", "מְחוּבָּר.", "הָדָא", "אָמְרָה", "הִפְרִישׁ", "מִפֵּירוֹת", "שֶׁלֹּא", "הֵבִיאוּ", "שְׁלִישׁ", "לֹא", "קָדְשׁוּ."]

abbrev passes (ripe total : Nat) := 3 * ripe ≥ total

theorem textualCase (r t : Nat) :
    ((words.drop 9).take 7 = ["הִפְרִישׁ", "מִפֵּירוֹת", "שֶׁלֹּא", "הֵבִיאוּ", "שְׁלִישׁ", "לֹא", "קָדְשׁוּ."]) ∧
    (¬ passes r t ↔ r + r + r < t) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

theorem consequence (n : Nat) :
    ((words.drop 2).take 5 = ["שֶׁהַקְּדוּשָׁה", "חָלָה", "עָלֶיהָ", "כֶּשֶׁהוּא", "מְחוּבָּר."] ∧
     (words.drop 11).take 5 = ["שֶׁלֹּא", "הֵבִיאוּ", "שְׁלִישׁ", "לֹא", "קָדְשׁוּ."]) ∧
    (0 < n → passes n (3*n) ∧ ¬ passes (n-1) (3*n)) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

end Talmud.StandingCropsBeforeOneThird
