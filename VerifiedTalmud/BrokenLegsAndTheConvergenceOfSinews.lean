import VerifiedTalmud.Catalog
/-! 57a:2. The first flag marks broken legs, the second torn sinews at their convergence. Broken legs alone do not render the bird a tereifa. The flags are as before. Torn sinews would disqualify the bird, so Rava checked each bird before declaring the basket kosher. -/
namespace Talmud.BrokenLegsAndTheConvergenceOfSinews
open Catalog

def words : List String := ["נשתברו", "רגליה:", "ההוא", "צנא", "דאינקורי", "דאתיא", "לקמיה", "דרבא", "בדקיה", "רבא", "בצומת", "הגידין", "ואכשריה"]

abbrev kosherBird (legsBroken sinewsTorn : Bool) := !sinewsTorn || (legsBroken && !sinewsTorn)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["בדקיה", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["נשתברו", "רגליה:", "ההוא", "צנא", "דאינקורי"]) ∧
    (kosherBird b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 5 = ["בדקיה", "רבא", "בצומת", "הגידין", "ואכשריה"]) ∧
    (kosherBird b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrokenLegsAndTheConvergenceOfSinews
