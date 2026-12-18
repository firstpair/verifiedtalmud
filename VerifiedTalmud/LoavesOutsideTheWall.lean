import VerifiedTalmud.Catalog
/-! 78b:1. The flags say whether inside the wall and whether crusted. Not consecrated. -/
namespace Talmud.LoavesOutsideTheWall
open Catalog

def words : List String := ["מתני׳", "השוחט", "את", "התודה", "לפנים", "ולחמה", "חוץ", "לחומה", "לא", "קדש", "הלחם", "שחטה", "עד", "שלא", "קרמו", "פניה", "בתנור", "ואפילו", "קרמו", "כולן", "חוץ", "מאחד", "מהן", "לא", "קדש", "הלחם:"]

abbrev consecrated2898 (insideWall crusted : Bool) : Bool := insideWall && crusted

theorem textualCase  :
    ((words.drop 1).take 10 = ["השוחט", "את", "התודה", "לפנים", "ולחמה", "חוץ", "לחומה", "לא", "קדש", "הלחם"]) ∧
    (consecrated2898 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 9 = ["ואפילו", "קרמו", "כולן", "חוץ", "מאחד", "מהן", "לא", "קדש", "הלחם:"]) ∧
    (consecrated2898 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoavesOutsideTheWall
