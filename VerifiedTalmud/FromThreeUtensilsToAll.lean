import VerifiedTalmud.Catalog
/-! 123b:8. Only three utensils; flags: the final rule applies, the item is one of the excluded large saw and plow peg, it is one of the first three. After repeated permissions, every utensil may be moved except the large saw and the plow peg. -/
namespace Talmud.FromThreeUtensilsToAll
open Catalog

def words : List String := ["ת\"ר", "בראשונה", "היו", "אומרים", "שלשה", "כלים", "ניטלין", "בשבת", "מקצוע", "של", "דבילה", "וזוהמא", "ליסטרן", "של", "קדרה", "וסכין", "קטנה", "שעל", "גבי", "שלחן", "התירו", "וחזרו", "והתירו", "וחזרו", "והתירו", "עד", "שאמרו", "כל", "הכלים", "ניטלין", "בשבת", "חוץ", "מן", "מסר", "הגדול", "ויתד", "של", "מחרישה"]

abbrev movable (finalRule excluded firstThree : Bool) : Bool := if finalRule then !excluded else firstThree

theorem textualCase  :
    ((words.drop 1).take 7 = ["בראשונה", "היו", "אומרים", "שלשה", "כלים", "ניטלין", "בשבת"]) ∧
    (movable false false true = true ∧ movable false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 8 = ["עד", "שאמרו", "כל", "הכלים", "ניטלין", "בשבת", "חוץ", "מן"]) ∧
    (movable true false false = true ∧ movable true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromThreeUtensilsToAll
