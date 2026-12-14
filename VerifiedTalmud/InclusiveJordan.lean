import VerifiedTalmud.Catalog

namespace Talmud.InclusiveJordan
open Catalog

/- SOURCE: Sotah 34a:5.
MODELING: Read Joshua's conditional warning with the Gemara's inclusive gloss on otikhem. Use no converse. -/

def warning (p : Person) (fulfilled : Prop) (leaderSafe : Prop) (peopleSafe : Prop) := p=«joshua» ∧ (¬fulfilled → ¬leaderSafe ∧ ¬peopleSafe)

def collective (fulfilled : Prop) (peopleSafe : Prop) := ¬fulfilled → ¬peopleSafe

theorem addedContent (fulfilled : Prop) (leaderSafe : Prop) (peopleSafe : Prop) : collective fulfilled peopleSafe ∧ ¬warning «joshua» fulfilled leaderSafe peopleSafe ↔ ¬fulfilled ∧ leaderSafe ∧ ¬peopleSafe := by
  unfold warning collective at *
  grind

theorem separatedOutcomes (fulfilled : Prop) (leaderSafe : Prop) (peopleSafe : Prop) : warning «joshua» fulfilled leaderSafe peopleSafe → ¬(leaderSafe ↔ peopleSafe) → fulfilled := by
  unfold warning at *
  grind

end Talmud.InclusiveJordan
