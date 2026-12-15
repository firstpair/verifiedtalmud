import VerifiedTalmud.Catalog
/-! 88a:8. For adult children, Hebrew slaves and a wife only with their knowledge; flags: the member is adult, they consented. For minors and Canaanite slaves he may slaughter with or without their knowledge. -/
namespace Talmud.SlaughteringOnBehalfOfHouseholdMembers
open Catalog

def words : List String := ["תניא", "אידך", "לא", "ישחוט", "אדם", "לא", "על", "ידי", "בנו", "ובתו", "הגדולים", "ועל", "ידי", "עבדו", "ושפחתו", "העברים", "ועל", "יד", "אשתו", "אלא", "מדעתן", "אבל", "שוחט", "הוא", "על", "ידי", "בנו", "ובתו", "הקטנים", "ועל", "ידי", "עבדו", "ושפחתו", "הכנענים", "בין", "מדעתן", "ובין", "שלא", "מדעתן", "וכולן", "ששחטו", "ושחט", "רבן", "עליהן", "יוצאין", "בשל", "רבן", "ואין", "יוצאין", "בשל", "עצמן"]

abbrev mayOnBehalf (adult consent : Bool) : Bool := !adult || consent

theorem textualCase (a : Bool) :
    ((words.drop 2).take 9 = ["לא", "ישחוט", "אדם", "לא", "על", "ידי", "בנו", "ובתו", "הגדולים"]) ∧
    (mayOnBehalf true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 34).take 5 = ["בין", "מדעתן", "ובין", "שלא", "מדעתן"]) ∧
    (mayOnBehalf false false = true ∧ mayOnBehalf false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteringOnBehalfOfHouseholdMembers
