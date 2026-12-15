import VerifiedTalmud.Catalog
/-! 94a:8. First flag: he stipulated in advance; second: he had already obligated himself as a bailee. Because he never bound himself to the Torah’s bailee rules, he is exempt. First flag: the stipulation contradicts the Torah; second: it was made before he was bound at all. The whole mishna follows Rabbi Meir (ר״מ), and here differs because nothing was ever obligated. -/
namespace Talmud.BaileeWhoNeverBoundHimself
open Catalog

def words : List String := ["אלא", "כולה", "ר\"מ", "היא", "ושאני", "הכא", "דמעיקרא", "לא", "שעבד", "נפשיה"]

abbrev exempt (stipulated boundHimself : Bool) : Bool := stipulated && !boundHimself
abbrev conditionVoid (againstTorah notYetBound : Bool) : Bool := againstTorah && !notYetBound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["דמעיקרא", "לא", "שעבד", "נפשיה"]) ∧
    (exempt true false = true ∧ exempt s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 2 = ["ושאני", "הכא"]) ∧
    (conditionVoid true false = true ∧ conditionVoid true true = false ∧ conditionVoid false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BaileeWhoNeverBoundHimself
