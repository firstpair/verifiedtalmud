import VerifiedTalmud.Catalog
/-! 29a:7–8. Poured. Bad sign. -/
namespace Talmud.EclipseBadSign
open Catalog

def paragraph7 : List String := ["משל", "למה", "הדבר", "דומה:", "איבעיא", "להו", "מי", "שפך", "למי", "ת\"ש", "דתניא", "שפך", "לו", "רבו", "קיתון", "על", "פניו", "ואמר", "לו", "אי", "אפשי", "בשמושך"]
def paragraph8 : List String := ["ת\"ר", "בזמן", "שהחמה", "לוקה", "סימן", "רע", "לכל", "העולם", "כולו", "משל", "למה", "הדבר", "דומה", "למלך", "בשר", "ודם", "שעשה", "סעודה", "לעבדיו", "והניח", "פנס", "לפניהם", "כעס", "עליהם", "ואמר", "לעבדו", "טול", "פנס", "מפניהם", "והושיבם", "בחושך"]

def words : List String := paragraph7 ++ paragraph8
abbrev bad5381 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 6 = ["שפך", "לו", "רבו", "קיתון", "על", "פניו"]) ∧
    (bad5381 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 8 = ["בזמן", "שהחמה", "לוקה", "סימן", "רע", "לכל", "העולם", "כולו"]) ∧
    (bad5381 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EclipseBadSign
