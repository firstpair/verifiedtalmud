import VerifiedTalmud.Catalog
/-! 129b:5. Why not. God guards the simple. -/
namespace Talmud.TuesdayBloodletting
open Catalog

def words : List String := ["בתלתא", "בשבתא", "מאי", "טעמא", "לא", "משום", "דקיימא", "ליה", "מאדים", "בזווי", "מעלי", "שבתא", "נמי", "קיימא", "בזווי", "כיון", "דדשו", "ביה", "רבים", "(תהלים", "קטז,", "ו)", "שומר", "פתאים", "ה'"]

abbrev guarded4793 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["בתלתא", "בשבתא", "מאי", "טעמא", "לא"]) ∧
    (guarded4793 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 3 = ["שומר", "פתאים", "ה'"]) ∧
    (guarded4793 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TuesdayBloodletting
