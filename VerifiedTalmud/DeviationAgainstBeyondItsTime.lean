import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:7. The first flag marks intent beyond its designated time, the second the penalty of karet. Rava bar Ahilai objects that intent beyond its time has its own stringency. Intent to eat beyond its time renders the offering piggul, punishable by karet. -/
namespace Talmud.DeviationAgainstBeyondItsTime
open Catalog

def words : List String := ["מתקיף", "לה", "רבא", "בר", "אהילאי", "מה", "לחוץ", "לזמנו", "שכן", "כרת"]

abbrev stricter (beyondTime karet : Bool) : Bool := beyondTime && karet

def inPassage (p : Person) : Bool :=
  if p = «rava-b-ahilai» then decide ((words.drop 2).take 3 = ["רבא", "בר", "אהילאי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava-b-ahilai» = true ∧
     (words.drop 0).take 5 = ["מתקיף", "לה", "רבא", "בר", "אהילאי"]) ∧
    (stricter true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava-b-ahilai» = true ∧
     (words.drop 5).take 5 = ["מה", "לחוץ", "לזמנו", "שכן", "כרת"]) ∧
    (stricter b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DeviationAgainstBeyondItsTime
