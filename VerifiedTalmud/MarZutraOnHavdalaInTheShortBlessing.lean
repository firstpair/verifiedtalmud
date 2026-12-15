import VerifiedTalmud.Catalog
/-! 29a:18. The first flag says the abridged blessing “Grant us understanding” is said, the second that the objection is answered. Mar Zutra asks why havdala is not included in it. The paragraph ends “it is difficult”: no answer is given here, so havdala is not included. -/
namespace Talmud.MarZutraOnHavdalaInTheShortBlessing
open Catalog

def words : List String := ["מתקיף", "לה", "מר", "זוטרא", "ונכללה", "מכלל", "הביננו", "ה'", "אלהינו", "המבדיל", "בין", "קדש", "לחול", "קשיא:"]

abbrev includeHavdala (abridged objectionAnswered : Bool) : Bool := abridged && objectionAnswered

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 2).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 0).take 7 = ["מתקיף", "לה", "מר", "זוטרא", "ונכללה", "מכלל", "הביננו"]) ∧
    (includeHavdala a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 9).take 5 = ["המבדיל", "בין", "קדש", "לחול", "קשיא:"]) ∧
    (includeHavdala a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MarZutraOnHavdalaInTheShortBlessing
