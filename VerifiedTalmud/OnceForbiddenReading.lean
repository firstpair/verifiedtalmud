import VerifiedTalmud.Catalog
/-! 28a:3. The proposed reading attributed to Rabbi Elazar. The end of the paragraph objects to assigning him the opening clause. -/
namespace Talmud.OnceForbiddenReading
open Catalog

def words : List String := ["ולימא", "ליה", "רבי", "אלעזר", "היא", "דאמר", "כיון", "שעמדה", "עליו", "שעה", "אחת", "באיסור", "נאסרה", "עליו", "עולמית", "מדסיפא", "ר'", "אלעזר", "רישא", "לאו", "רבי", "אלעזר"]

def barred (history : List Bool) : Prop := true ∈ history

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["רבי", "אלעזר", "היא"]) else
  false

theorem persists (xs ys : List Bool) (h : barred xs) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 9 = ["כיון", "שעמדה", "עליו", "שעה", "אחת", "באיסור", "נאסרה", "עליו", "עולמית"]) ∧
    (barred (xs ++ ys)) := by
  refine ⟨by decide, ?_⟩
  exact List.mem_append_left _ h

theorem onePeriod (xs ys : List Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 3 = ["שעה", "אחת", "באיסור"] ∧
     (words.drop 18).take 4 = ["רישא", "לאו", "רבי", "אלעזר"]) ∧
    (barred (xs ++ true :: ys)) := by
  refine ⟨by decide, ?_⟩
  simp [barred]

end Talmud.OnceForbiddenReading
