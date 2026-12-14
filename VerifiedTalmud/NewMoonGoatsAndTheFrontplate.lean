import VerifiedTalmud.Catalog
/-! 9b:6–7. The first flag marks the shared word “sin” in both verses, the second that the frontplate atones for impurity of the meat. Both together carry atonement for impure meat over to the goat. The first flag marks the words “the sin of the congregation”, the second meat that goes up on the altar. The verse speaks of the congregation, so eaten meat is covered too. -/
namespace Talmud.NewMoonGoatsAndTheFrontplate
open Catalog

def paragraph6 : List String := ["א\"ר", "אלעזר", "א\"ר", "אושעיא", "מאי", "טעמיה", "דר\"ש", "אמר", "קרא", "(ויקרא", "י,", "יז)", "ואותה", "נתן", "לכם", "לשאת", "את", "עון", "העדה", "והאי", "קרא", "בשעיר", "דר\"ח", "כתיב", "ויליף", "עון", "עון", "מציץ", "נאמר", "כאן", "עון", "ונאמר", "להלן", "(שמות", "כח,", "מג)", "עון", "מה", "להלן", "טומאת", "בשר", "אף", "כאן", "טומאת", "בשר"]
def paragraph7 : List String := ["אי", "מה", "להלן", "עולין", "אף", "כאן", "עולין", "עון", "העדה", "כתיב"]

def words : List String := paragraph6 ++ paragraph7
abbrev atonesForMeat (sameWord frontplateForMeat : Bool) := sameWord && frontplateForMeat
abbrev coversEaten (forCongregation ascends : Bool) := forCongregation || ascends

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 3 = ["אושעיא", "מאי", "טעמיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 24).take 4 = ["ויליף", "עון", "עון", "מציץ"]) ∧
    (atonesForMeat true true = true ∧ atonesForMeat false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 52).take 3 = ["עון", "העדה", "כתיב"]) ∧
    (coversEaten true a = true ∧ coversEaten false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NewMoonGoatsAndTheFrontplate
