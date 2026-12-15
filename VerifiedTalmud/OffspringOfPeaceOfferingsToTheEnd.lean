import VerifiedTalmud.Catalog
/-! 17b:3. The first flag marks a peace offering, the second an offspring or substitute, down any number of generations. They are peace offerings like their mother. They require placing hands, libations, and waving of the breast and of the thigh: four items as the definition counts them. -/
namespace Talmud.OffspringOfPeaceOfferingsToTheEnd
open Catalog

def words : List String := ["מתני׳", "אלו", "קדשים", "שוולדותיהן", "ותמורותיהן", "כיוצא", "בהן", "ולד", "שלמים", "ותמורתן", "ולדן", "וולד", "ולדן", "עד", "סוף", "כל", "העולם", "הרי", "הן", "שלמים", "וטעונין", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]

abbrev likeMother (peaceOffering offspring : Bool) : Bool := peaceOffering && offspring
abbrev requirements : Nat := 4

theorem textualCase (o : Bool) :
    ((words.drop 10).take 10 = ["ולדן", "וולד", "ולדן", "עד", "סוף", "כל", "העולם", "הרי", "הן", "שלמים"]) ∧
    (likeMother true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Nat) :
    ((words.drop 20).take 6 = ["וטעונין", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]) ∧
    (n = requirements → n = 4) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.OffspringOfPeaceOfferingsToTheEnd
