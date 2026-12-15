import VerifiedTalmud.Catalog
/-! 12b:11. The flags mark that the disqualification was resolved and that he is the first priest. The first returns to his service. The flags mark that he is the second and that he was appointed. Having been appointed, all the commandments of the High Priesthood remain on him. -/
namespace Talmud.DisqualifiedHighPriestReturns
open Catalog

def words : List String := ["ת\"ר", "אירע", "בו", "פסול", "ומינו", "אחר", "תחתיו", "ראשון", "חוזר", "לעבודתו", "שני", "כל", "מצות", "כהונה", "גדולה", "עליו", "דברי", "ר'", "מאיר"]

abbrev firstReturns (resolved isFirst : Bool) : Bool := resolved && isFirst
abbrev bound (isSecond appointed : Bool) : Bool := appointed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 1 = ["מאיר"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 3 = ["ראשון", "חוזר", "לעבודתו"]) ∧
    (firstReturns r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 6 = ["שני", "כל", "מצות", "כהונה", "גדולה", "עליו"]) ∧
    (bound true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DisqualifiedHighPriestReturns
