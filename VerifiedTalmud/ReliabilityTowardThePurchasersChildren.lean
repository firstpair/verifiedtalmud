import VerifiedTalmud.Catalog
/-! Bava Metzia 15b:18 assigns avoiding blame to Mar Zutra and keeping faith to Rav Ashi. The proposal lets only the second motive extend to the children. Compare Mar Zutra and Rav Ashi under the objection in 16a:2. The original purchaser has died. Track separately whether the two motives extend to the children. -/
namespace Talmud.ReliabilityTowardThePurchasersChildren
open Catalog

def earlier : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דמית", "לוקח", "מאן", "דאמר", "ניחא", "ליה", "דלא", "לקרייה", "גזלנא"]
def later : List String := ["הא", "מית", "ליה", "ומאן", "דאמר", "ניחא", "ליה", "דליקום", "בהמנותיה", "בהדי", "בני", "נמי", "ניחא", "ליה", "דליקום", "בהמנותיה"]

def context15b18 : List String := ["מאי","טעמא","מר","זוטרא","אמר","ניחא","ליה","דלא","נקרייה","גזלנא","רב","אשי","אמר","ניחא","ליה","דליקו","בהמנותיה"]
abbrev reports1882 (a b : Person) := a = «mar-zutra» ∧ b = «rav-ashi» ∧
  (context15b18.drop 2).take 2 = ["מר","זוטרא"] ∧ (context15b18.drop 10).take 2 = ["רב","אשי"]
abbrev motive1882 (alive heirs : Bool) := alive || heirs

theorem textualCase (a h : Bool) :
    (reports1882 «mar-zutra» «rav-ashi» ∧ (earlier.drop 4).take 2 = ["דמית","לוקח"] ∧ later.take 3 = ["הא","מית","ליה"]) ∧
    (motive1882 a false ≠ motive1882 a h ↔ a = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence (b f : Bool) :
    (reports1882 «mar-zutra» «rav-ashi» ∧ earlier.drop 10 = ["דלא","לקרייה","גזלנא"] ∧ later.drop 9 = ["בהדי","בני","נמי","ניחא","ליה","דליקום","בהמנותיה"]) ∧
    (motive1882 false b = motive1882 false f ↔ b = f) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.ReliabilityTowardThePurchasersChildren
