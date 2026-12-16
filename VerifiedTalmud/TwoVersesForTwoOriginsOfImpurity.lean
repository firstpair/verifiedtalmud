import VerifiedTalmud.Catalog
/-! 16b:1. Rabbi Elazar places Numbers 19:13 beside 19:20. Represent impurity acquired outside by false and inside the courtyard by true. Assigning the verses to distinct cases covers both origins. Assume the first verse already addresses impurity contracted outside. In the two-case reading, covering both cases forces the second assignment to be inside. The conditions on delay in leaving remain fixed. -/
namespace Talmud.TwoVersesForTwoOriginsOfImpurity
open Catalog

def words : List String := ["נטמא", "בעזרה", "ונעלמה", "ממנו", "טומאה", "וכו':", "טומאה", "בעזרה", "מנלן", "א\"ר", "אלעזר", "כתוב", "אחד", "אומר", "(במדבר", "יט,", "יג)", "את", "משכן", "ה'", "טמא", "וכתוב", "אחד", "אומר", "(במדבר", "יט,", "כ)", "כי", "את", "מקדש", "ה'", "טמא", "(אם", "אינו", "ענין", "לטומאה", "שבחוץ", "תנהו", "ענין", "לטומאה", "שבפנים)"]

abbrev covered890 (first second inside : Bool) := inside = first ∨ inside = second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 1 = ["אלעזר"]) else
  false

theorem textualCase (inside : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 4 = ["את", "משכן", "ה'", "טמא"] ∧
     (words.drop 27).take 5 = ["כי", "את", "מקדש", "ה'", "טמא"]) ∧
    (covered890 false true inside) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> decide

theorem consequence (second : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 37).take 4 = ["תנהו", "ענין", "לטומאה", "שבפנים)"]) ∧
    ((covered890 false second false ∧ covered890 false second true) ↔ second = true) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

end Talmud.TwoVersesForTwoOriginsOfImpurity
