import VerifiedTalmud.Catalog
/-! 6b:18. A true flag marks the condemned man as the one who caused injury and a false flag marks others who injured him. He exempts the condemned man as well. -/
namespace Talmud.CondemnedManInjuries
open Catalog

def words : List String := ["ואיכא", "דמתני", "לה", "אהא", "היוצא", "ליהרג", "הוא", "שחבל", "באחרים", "חייב", "אחרים", "שחבלו", "בו", "פטורין", "רבי", "שמעון", "בן", "אלעזר", "אומר", "אף", "הוא", "אם", "חבל", "באחרים", "פטור", "שלא", "ניתן", "לחזרת", "עמידת", "בית", "דין"]

abbrev firstView (he : Bool) := he
abbrev elazarView (_he : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 15).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 6).take 8 = ["הוא", "שחבל", "באחרים", "חייב", "אחרים", "שחבלו", "בו", "פטורין"]) ∧
    (firstView h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 19).take 6 = ["אף", "הוא", "אם", "חבל", "באחרים", "פטור"]) ∧
    (firstView h ≠ elazarView h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CondemnedManInjuries
