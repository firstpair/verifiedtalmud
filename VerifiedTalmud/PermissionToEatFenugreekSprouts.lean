import VerifiedTalmud.Catalog
/-! 2:2:3. The opening mishna supplies second-tithe fenugreek. Read the explicit permission as imposing no positive obligation in this clause. Compare only the decision whether to eat the sprouts. This does not authorize a different use of the produce. -/
namespace Talmud.PermissionToEatFenugreekSprouts
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא", "מוּתֶּרֶת", "לְהֵיאָכֵל", "צִמְחוֹנִין."]

abbrev conforms1101 (required eaten : Bool) := !required || eaten
abbrev licensed1101 (eaten : Bool) := conforms1101 false eaten

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["כֵּינִי", "מַתְנִיתָא", "מוּתֶּרֶת", "לְהֵיאָכֵל", "צִמְחוֹנִין."]) ∧
    (licensed1101 e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 2).take 3 = ["מוּתֶּרֶת", "לְהֵיאָכֵל", "צִמְחוֹנִין."]) ∧
    (licensed1101 e ≠ conforms1101 true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PermissionToEatFenugreekSprouts
