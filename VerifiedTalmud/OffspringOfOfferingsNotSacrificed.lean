import VerifiedTalmud.Catalog
/-! 18b:2–3. The first flag marks the offspring of a peace offering, the second the first generation. The word “he” teaches that the offspring of a peace offering is sacrificed, not the offspring of other offerings, nor the offspring’s offspring. The first flag marks offerings that are male (burnt and guilt offerings), the second a sin offering, whose offspring is left to die by tradition. Neither case needs a verse, so the Gemara asks which offspring is meant. -/
namespace Talmud.OffspringOfOfferingsNotSacrificed
open Catalog

def paragraph2 : List String := ["הוא", "קרב", "ואין", "ולד", "כל", "הקדשים", "קרב"]
def paragraph3 : List String := ["ולד", "דמאי", "אי", "דעולה", "ואשם", "זכרים", "הם", "ולא", "בני", "ולד", "הם", "אי", "דחטאת", "הילכתא", "גמירי", "לה", "דלמיתה", "אזלא"]

def words : List String := paragraph2 ++ paragraph3
abbrev sacrificed (peaceOffering firstGeneration : Bool) : Bool := peaceOffering && firstGeneration
abbrev verseNeeded (male sinOfferingTradition : Bool) : Bool := !male && !sinOfferingTradition

theorem textualCase (g : Bool) :
    ((words.drop 0).take 7 = ["הוא", "קרב", "ואין", "ולד", "כל", "הקדשים", "קרב"]) ∧
    (sacrificed true g = g ∧ sacrificed false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (t m : Bool) :
    ((words.drop 12).take 6 = ["זכרים", "הם", "ולא", "בני", "ולד", "הם"] ∧
     (words.drop 23).take 2 = ["דלמיתה", "אזלא"]) ∧
    (verseNeeded true t = false ∧ verseNeeded m true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.OffspringOfOfferingsNotSacrificed
