import VerifiedTalmud.Catalog
/-! 103a:7. The first coordinate tracks the daily burnt offering’s priority in time. The second tracks original designation in the hide discussion. In the application, initial designation distinguishes the offering from one bought with surplus. The daily sequence cannot decide that question. -/
namespace Talmud.TwoMeaningsOfFirstForRava
open Catalog

def words : List String := ["כדאמר", "רבא", "העולה", "עולה", "ראשונה", "ה\"נ", "העולה", "עולה", "ראשונה"]

abbrev firstReading (daily originalDesignation : Bool) := (daily,originalDesignation)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["כדאמר", "רבא", "העולה", "עולה", "ראשונה"]) ∧
    ((firstReading true o).1 = true ∧ (firstReading false o).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["ה\"נ", "העולה", "עולה", "ראשונה"]) ∧
    ((firstReading d true).2 = true ∧ (firstReading d false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoMeaningsOfFirstForRava
