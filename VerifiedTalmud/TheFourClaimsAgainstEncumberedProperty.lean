import VerifiedTalmud.Catalog
/-! 5:3:1. Count the two maintenance beneficiaries separately. Other stands for any claim outside this enumeration, whose merits are left open. The modeled exclusion attaches to the source of collection. For every listed claim, changing to unencumbered property removes this particular bar without establishing collectability on other grounds. -/
namespace Talmud.TheFourClaimsAgainstEncumberedProperty
open Catalog

def words : List String := ["משנה:", "אֵין", "מוֹצִיאִין", "לַאֲכִילַת", "פֵּירוֹת", "וְלִשְׁבָח", "קַרְקָעוֹת", "וְלִמְזוֹן", "הָאִשָּׁה", "וְהַבָּנוֹת", "מִנְּכָסִים", "מְשׁוּעְבָּדִין", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם."]

inductive Claim1054 where
  | produce | improvements | wifeSupport | daughterSupport | other
  deriving DecidableEq
open Claim1054
def excluded1054 (c : Claim1054) (encumbered : Bool) := encumbered && decide (c ≠ other)

theorem textualCase (c : Claim1054) :
    ((words.drop 1).take 11 = ["אֵין", "מוֹצִיאִין", "לַאֲכִילַת", "פֵּירוֹת", "וְלִשְׁבָח", "קַרְקָעוֹת", "וְלִמְזוֹן", "הָאִשָּׁה", "וְהַבָּנוֹת", "מִנְּכָסִים", "מְשׁוּעְבָּדִין"]) ∧
    (excluded1054 c true = true ↔ c = produce ∨ c = improvements ∨ c = wifeSupport ∨ c = daughterSupport) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Claim1054) :
    ((words.drop 10).take 5 = ["מִנְּכָסִים", "מְשׁוּעְבָּדִין", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם."]) ∧
    (excluded1054 c true ≠ excluded1054 c false ↔ c ≠ other) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheFourClaimsAgainstEncumberedProperty
