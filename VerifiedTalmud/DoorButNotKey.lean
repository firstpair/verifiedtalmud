import VerifiedTalmud.Catalog
/-! 65a:11. The flag says whether the item is fixed. Fixed yes, portable no. -/
namespace Talmud.DoorButNotKey
open Catalog

def words : List String := ["מתני׳", "המוכר", "את", "הבית", "מכר", "את", "הדלת", "אבל", "לא", "את", "המפתח", "מכר", "את", "המכתשת", "קבועה", "אבל", "לא", "את", "המיטלטלת", "מכר", "את", "האיצטרוביל", "אבל", "לא", "את", "הקלת", "ולא", "את", "התנור", "ולא", "את", "הכירים", "בזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו"]

abbrev sold3058 (fixed : Bool) : Bool := fixed

theorem textualCase  :
    ((words.drop 1).take 10 = ["המוכר", "את", "הבית", "מכר", "את", "הדלת", "אבל", "לא", "את", "המפתח"]) ∧
    (sold3058 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["מכר", "את", "המכתשת", "קבועה", "אבל", "לא", "את", "המיטלטלת"]) ∧
    (sold3058 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoorButNotKey
