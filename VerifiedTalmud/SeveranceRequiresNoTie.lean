import VerifiedTalmud.Catalog
/-! 83a:7. A true flag marks a tie that remains between husband and wife after the document is given. The reply is directed at a divorce that leaves the woman forbidden to one man. -/
namespace Talmud.SeveranceRequiresNoTie
open Catalog

def words : List String := ["נענה", "רבי", "אלעזר", "בן", "עזריה", "ואמר", "כריתות", "דבר", "הכורת", "בינו", "לבינה", "הא", "למדת", "שאין", "זה", "כריתות"]

abbrev severs (remainingTie : Bool) := !remainingTie

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 2).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 6).take 5 = ["כריתות", "דבר", "הכורת", "בינו", "לבינה"]) ∧
    (severs t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 11).take 5 = ["הא", "למדת", "שאין", "זה", "כריתות"]) ∧
    (severs t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SeveranceRequiresNoTie
