import VerifiedTalmud.Catalog
/-! 101a:11. In Ravina’s example the owners differ and neither applied the dye. Use the dye value as the claim if its value remains legally present. Test only the claim to dye on the wool. The underlying dilemma stays open. -/
namespace Talmud.DyeAppliedByAMonkey
open Catalog

def words : List String := ["רבינא", "אמר", "הכא", "במאי", "עסקינן", "כגון", "דצמר", "דחד", "וסמנין", "דחד", "וקאתי", "קוף", "וצבעיה", "לההוא", "צמר", "בהנך", "סמנין", "יש", "שבח", "סמנין", "על", "גבי", "צמר", "דאמר", "ליה", "הב", "לי", "סמנאי", "דגבך", "נינהו", "או", "דלמא", "אין", "שבח", "סמנין", "על", "גבי", "צמר", "ואמר", "ליה", "לית", "לך", "גבאי", "כלום"]

abbrev demand (separate persists : Bool) (dye : Nat) := if separate && persists then dye else 0

theorem textualCase (n : Nat) :
    ((words.drop 6).take 7 = ["דצמר", "דחד", "וסמנין", "דחד", "וקאתי", "קוף", "וצבעיה"] ∧
     (words.drop 17).take 6 = ["יש", "שבח", "סמנין", "על", "גבי", "צמר"] ∧
     (words.drop 25).take 5 = ["הב", "לי", "סמנאי", "דגבך", "נינהו"]) ∧
    (demand true true n ≠ demand true false n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [demand]; omega

theorem consequence (n k : Nat) :
    ((words.drop 30).take 14 = ["או", "דלמא", "אין", "שבח", "סמנין", "על", "גבי", "צמר", "ואמר", "ליה", "לית", "לך", "גבאי", "כלום"]) ∧
    (demand true false (n+k) = demand true false n) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.DyeAppliedByAMonkey
