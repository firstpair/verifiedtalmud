import VerifiedTalmud.Catalog
/-! 92a:6. The same community in the World to Come. A number identifies the community, and the option records this promise alone. The reading preserves the identity of those guided. Distinct input identifiers give distinct promised communities. -/
namespace Talmud.LeadingTheSameCommunityGently
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "כל", "פרנס", "שמנהיג", "את", "הצבור", "בנחת", "זוכה", "ומנהיגם", "לעוה\"ב", "שנאמר", "(ישעיהו", "מט,", "י)", "כי", "מרחמם", "ינהגם", "ועל", "מבועי", "מים", "ינהלם"]

abbrev promisedCommunity (gentle : Bool) (community : Nat) := if gentle then some community else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 9 = ["כל", "פרנס", "שמנהיג", "את", "הצבור", "בנחת", "זוכה", "ומנהיגם", "לעוה\"ב"]) ∧
    (promisedCommunity true c = some c) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a b : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 3 = ["כי", "מרחמם", "ינהגם"]) ∧
    (promisedCommunity true a = promisedCommunity true b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [promisedCommunity]

end Talmud.LeadingTheSameCommunityGently
