import VerifiedTalmud.Catalog
/-! 67a:13. The flags mark an orphan girl and an orphan boy. The girl is provided for first. The flags mark that the orphan is a man and that he is needy. A needy man goes from door to door; a woman does not, so her need is greater. -/
namespace Talmud.OrphanGirlProvidedFirst
open Catalog

def words : List String := ["ת\"ר", "יתום", "ויתומה", "שבאו", "להתפרנס", "מפרנסין", "את", "היתומה", "ואחר", "כך", "מפרנסין", "את", "היתום", "מפני", "שהאיש", "דרכו", "לחזור", "על", "הפתחים", "ואין", "אשה", "דרכה", "לחזור", "יתום", "ויתומה"]

abbrev servedFirst (girl boy : Bool) : Bool := girl || !boy
abbrev goesDoorToDoor (man : Bool) (needy : Bool) : Bool := man && needy

theorem textualCase (b : Bool) :
    ((words.drop 5).take 8 = ["מפרנסין", "את", "היתומה", "ואחר", "כך", "מפרנסין", "את", "היתום"]) ∧
    (servedFirst true b = true ∧ servedFirst false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Bool) :
    ((words.drop 13).take 6 = ["מפני", "שהאיש", "דרכו", "לחזור", "על", "הפתחים"]) ∧
    (goesDoorToDoor true true = true ∧ goesDoorToDoor false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.OrphanGirlProvidedFirst
