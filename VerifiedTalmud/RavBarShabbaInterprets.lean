import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37b:17. Rav bar Shabba; anyone the model marks as the interpreter is he. Before Rav Kahana, who is left unnamed under the project’s rule for plain Rav Kahana; the flags mark that the interpretation was offered and that the master was present. -/
namespace Talmud.RavBarShabbaInterprets
open Catalog

def words : List String := ["תרגומה", "רב", "בר", "שבא", "קמיה", "דרב", "כהנא"]

abbrev interprets (p : Person) : Bool := decide (p = «rav-bar-sheva»)
abbrev reportedBefore (offered masterPresent : Bool) : Bool := offered && masterPresent

def inPassage (p : Person) : Bool :=
  if p = «rav-bar-sheva» then decide ((words.drop 0).take 4 = ["תרגומה", "רב", "בר", "שבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-bar-sheva» = true ∧
     (words.drop 0).take 4 = ["תרגומה", "רב", "בר", "שבא"]) ∧
    (∀ p : Person, interprets p = true → p = «rav-bar-sheva») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (o : Bool) :
    (inPassage «rav-bar-sheva» = true ∧
     (words.drop 4).take 3 = ["קמיה", "דרב", "כהנא"]) ∧
    (reportedBefore true true = true ∧ reportedBefore o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavBarShabbaInterprets
