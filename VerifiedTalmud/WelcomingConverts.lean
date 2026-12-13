import VerifiedTalmud.Catalog

namespace Talmud.WelcomingConverts
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:1:5.
MODELING: Rav cautions against automatic rejection. Model his stated reason as requiring welcome where sincerity remains possible in a listed case. No inference of actual intent. -/

def welcomeRule (p : Person) (apparent : Prop) (sincerePossible : Prop) (welcome : Prop) := p=rav ∧ (apparent ∧ sincerePossible → welcome)

def reject (apparent : Prop) (welcome : Prop) := apparent → ¬welcome

theorem incompatibility (apparent : Prop) (sincerePossible : Prop) (welcome : Prop) : apparent → sincerePossible → ¬(welcomeRule rav apparent sincerePossible welcome ∧ reject apparent welcome) := by
  unfold welcomeRule reject at *
  grind

theorem limitsOfRejection (apparent : Prop) (sincerePossible : Prop) (welcome : Prop) : apparent → reject apparent welcome → (welcomeRule rav apparent sincerePossible welcome ↔ ¬sincerePossible) := by
  unfold welcomeRule reject at *
  grind

end Talmud.WelcomingConverts
