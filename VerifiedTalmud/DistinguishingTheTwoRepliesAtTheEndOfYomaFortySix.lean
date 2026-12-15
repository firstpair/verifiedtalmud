import VerifiedTalmud.Catalog
/-! 46a:14. The opening denies difficulty for both. The renewed first-person qualification introduces the explanation only for the speaker. Treat the disputed override as a Boolean property of a rite. The specific applications follow on the next page. -/
namespace Talmud.DistinguishingTheTwoRepliesAtTheEndOfYomaFortySix
open Catalog

def words : List String := ["אמר", "ליה", "לא", "לדידי", "קשיא", "ולא", "לרב", "חסדא", "קשיא", "לדידי", "לא", "קשיא", "סופו", "כתחילתו"]

abbrev otherView := «rav-chisda»
abbrev answered := (words.take 9)
abbrev rationale := words.drop 9
abbrev followsBeginning (start finish : Bool) := finish = start

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 7 = ["לא", "לדידי", "קשיא", "ולא", "לרב", "חסדא", "קשיא"] ∧
     (words.drop 9).take 5 = ["לדידי", "לא", "קשיא", "סופו", "כתחילתו"]) ∧
    (otherView = «rav-chisda» ∧ answered.getLast? = some "קשיא" ∧ rationale.head? = some "לדידי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 2 = ["סופו", "כתחילתו"]) ∧
    (followsBeginning s a → followsBeginning s b → a = b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases b <;> decide

end Talmud.DistinguishingTheTwoRepliesAtTheEndOfYomaFortySix
