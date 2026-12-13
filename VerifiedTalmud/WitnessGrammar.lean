import VerifiedTalmud.Catalog

namespace Talmud.WitnessGrammar
open Catalog

/- SOURCE: Yevamot 24b:14–15.
MODELING: Rava explains Rav’s reading through the plural wording indicating judicial action. Treat both interpretive links as premises in this case. -/

def witnessGrammar (p : Person) (plural : Prop) (court : Prop) (witnesses : Prop) := p=rava ∧ ((plural → court) ∧ (court → witnesses))

theorem criterion (plural : Prop) (court : Prop) (witnesses : Prop) (h : witnessGrammar rava plural court witnesses) (p : plural) : witnesses := by
  unfold witnessGrammar at *
  grind

theorem consequence (court : Prop) : witnessGrammar rava False court False ↔ ¬court := by
  unfold witnessGrammar at *
  grind

end Talmud.WitnessGrammar
