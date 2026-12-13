import VerifiedTalmud.Catalog
/-! 174a:3–4. Read four formula openings in each list. Classify only Huna’s examples. -/
namespace Talmud.GuarantorOpenings
open Catalog

def lend : List String := ["הלוהו", "ואני", "ערב", "הלוהו", "ואני", "פורע", "הלוהו", "ואני", "חייב", "הלוהו", "ואני", "(נותן)"]
def give : List String := ["תן", "לו", "ואני", "קבלן", "תן", "לו", "ואני", "פורע", "תן", "לו", "ואני", "חייב", "תן", "לו", "ואני", "(נותן)"]

inductive Status where | ordinary | unconditional deriving DecidableEq
def parse (p : Person) : List String → Option Status
  | "הלוהו" :: "ואני" :: _ => if p = «rav-huna» then some .ordinary else none
  | "תן" :: "לו" :: "ואני" :: _ => if p = «rav-huna» then some .unconditional else none
  | _ => none
def readAll (p : Person) (ws : List String) (step : Nat) :=
  (List.range 4).map fun i => parse p (ws.drop (i*step))
theorem eight : readAll «rav-huna» lend 3 = List.replicate 4 (some .ordinary) ∧
    readAll «rav-huna» give 4 = List.replicate 4 (some .unconditional) := by decide
theorem sameVerb : lend[5]? = give[7]? ∧ lend[8]? = give[11]? ∧ lend[11]? = give[15]? ∧
    parse «rav-huna» (lend.drop 3) ≠ parse «rav-huna» (give.drop 4) := by decide
theorem notEnding : ¬ ∃ f : Option String → Option Status,
    f lend[5]? = parse «rav-huna» (lend.drop 3) ∧ f give[7]? = parse «rav-huna» (give.drop 4) := by
  rintro ⟨f,a,b⟩
  exact sameVerb.2.2.2 (a.symm.trans ((congrArg f sameVerb.1).trans b))

end Talmud.GuarantorOpenings
