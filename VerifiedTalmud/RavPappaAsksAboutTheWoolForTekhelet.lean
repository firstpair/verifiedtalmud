import VerifiedTalmud.Catalog
/-! 47a:13–14. The first flag marks an animal someone bowed to, the second wool wanted for sky-blue wool. Rav Pappa asks whether such wool may be used for tekhelet. For priestly garments it is Rami bar Ḥama’s dilemma, and for ritual fringes it is Reish Lakish’s (ר״ל, written in abbreviation); Rav Pappa was not the first to ask. -/
namespace Talmud.RavPappaAsksAboutTheWoolForTekhelet
open Catalog

def paragraph13 : List String := ["בעי", "רב", "פפא", "המשתחוה", "לבהמה", "צמרה", "מהו", "לתכלת"]
def paragraph14 : List String := ["תכלת", "דמאי", "אי", "תכלת", "לכהנים", "היינו", "בעיא", "דרמי", "בר", "חמא", "ואי", "תכלת", "לציצית", "היינו", "בעיא", "דר\"ל"]

def words : List String := paragraph13 ++ paragraph14
abbrev woolQuestion (bowedToAnimal forTekhelet : Bool) : Bool := bowedToAnimal && forTekhelet
abbrev askedBefore (p : Person) : Bool := decide (p = «rami-b-hama») || decide (p = «rabbi-shimon-b-lakish»)
abbrev asker : Person := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בעי", "רב", "פפא"]) else
  if p = «rami-b-hama» then decide ((words.drop 15).take 3 = ["דרמי", "בר", "חמא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 1 = ["דר\"ל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 8 = ["בעי", "רב", "פפא", "המשתחוה", "לבהמה", "צמרה", "מהו", "לתכלת"]) ∧
    (asker = «rav-pappa» ∧ woolQuestion true true = true ∧ woolQuestion b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 5 = ["היינו", "בעיא", "דרמי", "בר", "חמא"]) ∧
    (askedBefore «rami-b-hama» = true ∧ askedBefore «rabbi-shimon-b-lakish» = true ∧ askedBefore «rav-pappa» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavPappaAsksAboutTheWoolForTekhelet
