import VerifiedTalmud.Catalog
/-! 34a:1. Flags: the one who swore is a fit witness (not a woman, relative or disqualified), the oath was taken before a court; the Torah did not treat women like men, relatives like non-relatives or the unfit like the fit. The number counts oaths administered to him; he is liable only once, and only before a court, so the verse speaks only of a monetary claim. -/
namespace Talmud.FineWitnessesExemptFromTheOath
open Catalog

def words : List String := ["כל", "אחת", "ואחת", "בפני", "ב\"ד", "ושלא", "בפני", "ב\"ד", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "עדות", "שלא", "עשה", "בה", "נשים", "כאנשים", "קרובים", "כרחוקים", "פסולין", "ככשרים", "ואינו", "חייב", "אלא", "אחת", "בפני", "ב\"ד", "אינו", "דין", "שלא", "יהא", "מדבר", "אלא", "בתביעת", "ממון"]

abbrev oathLiable (fitWitness beforeCourt : Bool) : Bool := fitWitness && beforeCourt
abbrev offeringsOwed (oaths : Nat) : Nat := min oaths 1

theorem textualCase (a b : Bool) :
    ((words.drop 13).take 10 = ["עדות", "שלא", "עשה", "בה", "נשים", "כאנשים", "קרובים", "כרחוקים", "פסולין", "ככשרים"]) ∧
    (oathLiable a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Nat) :
    ((words.drop 23).take 6 = ["ואינו", "חייב", "אלא", "אחת", "בפני", "ב\"ד"]) ∧
    (n ≥ 1 → offeringsOwed n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold offeringsOwed
  omega

end Talmud.FineWitnessesExemptFromTheOath
