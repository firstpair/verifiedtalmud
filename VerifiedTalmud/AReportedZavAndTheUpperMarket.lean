import VerifiedTalmud.Catalog
/-! 19b:7. The upper market is excluded. The test records the reach of the presumption for found spittle, without identifying its source. Even established presence of a zav does not identify particular spittle as his. A rule adding a second geographic exclusion for that presence would differ outside the upper market. -/
namespace Talmud.AReportedZavAndTheUpperMarket
open Catalog

def words : List String := ["רוקין", "תנינא", "דתנן", "כל", "הרוקין", "הנמצאין", "בירושלים", "טהורין", "חוץ", "משל", "שוק", "העליון", "לא", "צריכא", "אף", "על", "גב", "דאיתחזק", "זב"]

abbrev pure770 (upper _zavPresent : Bool) := !upper

theorem textualCase (u z : Bool) :
    ((words.drop 3).take 9 = ["כל", "הרוקין", "הנמצאין", "בירושלים", "טהורין", "חוץ", "משל", "שוק", "העליון"]) ∧
    (pure770 u z = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases z <;> decide

theorem consequence (u z : Bool) :
    ((words.drop 12).take 7 = ["לא", "צריכא", "אף", "על", "גב", "דאיתחזק", "זב"]) ∧
    (pure770 u z ≠ (pure770 u z && !z) ↔ u = false ∧ z = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases z <;> decide

end Talmud.AReportedZavAndTheUpperMarket
