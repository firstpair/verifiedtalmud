import VerifiedTalmud.Catalog
/-! 5a:16. The preceding clause supplies Beit Shammai’s permission for peace offerings. Compare these with burnt offerings on the Festival. The continuation permits both acts for Beit Hillel. The earlier restriction on laying hands concerns Beit Shammai. -/
namespace Talmud.FestivalBurntOfferingsAndHandPlacement
open Catalog

def words : List String := ["אבל", "לא", "עולות", "וב\"ה", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהן"]

abbrev bring1579 (hillel burnt : Bool) := hillel || !burnt
abbrev lean1579 (hillel burnt : Bool) := bring1579 hillel burnt && hillel

theorem textualCase (b : Bool) :
    ((words.drop 0).take 8 = ["אבל", "לא", "עולות", "וב\"ה", "אומרים", "מביאין", "שלמים", "ועולות"]) ∧
    (bring1579 true b ≠ bring1579 false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h b : Bool) :
    ((words.drop 5).take 5 = ["מביאין", "שלמים", "ועולות", "וסומכין", "עליהן"]) ∧
    ((bring1579 h b = true ∧ lean1579 h b = false) ↔ h = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.FestivalBurntOfferingsAndHandPlacement
