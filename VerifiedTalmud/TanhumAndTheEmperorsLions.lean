import VerifiedTalmud.Catalog
/-! 39a:10. The flags mark that Jews are circumcised and that the gentiles circumcise themselves. Circumcised Jews cannot undo it, so union needs the gentiles to circumcise. The flags mark that he was thrown in and that the lions were hungry. The heretic claims they were not hungry; then he is not eaten. -/
namespace Talmud.TanhumAndTheEmperorsLions
open Catalog

def words : List String := ["אמר", "ליה", "קיסר", "לר'", "תנחום", "תא", "ליהוו", "כולן", "לעמא", "חד", "אמר", "לחיי", "אנן", "דמהלינן", "לא", "מצינן", "מיהוי", "כוותייכו", "אתון", "מהליתו", "והוו", "כוותן", "א\"ל", "מימר", "שפיר", "קאמרת", "מיהו", "כל", "דזכי", "למלכא", "לשדיוה", "לביבר", "שדיוה", "לביבר", "ולא", "אכלוה", "א\"ל", "ההוא", "מינא", "האי", "דלא", "אכלוה", "משום", "דלא", "כפין", "הוא", "שדיוה", "ליה", "לדידיה", "ואכלוה"]

abbrev unitePossible (jewsCircumcised gentilesCircumcise : Bool) : Bool := !jewsCircumcised || gentilesCircumcise
abbrev eaten (thrownIn lionsHungry : Bool) : Bool := thrownIn && lionsHungry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum» then decide ((words.drop 4).take 1 = ["תנחום"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     (words.drop 12).take 6 = ["אנן", "דמהלינן", "לא", "מצינן", "מיהוי", "כוותייכו"]) ∧
    (unitePossible true g = true → g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     (words.drop 32).take 4 = ["שדיוה", "לביבר", "ולא", "אכלוה"]) ∧
    (eaten t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TanhumAndTheEmperorsLions
