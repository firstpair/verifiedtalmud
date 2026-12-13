import VerifiedTalmud.Catalog

namespace Talmud.PatriarchalCounts
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 16:1:7.
MODELING: Joshua ben Levi’s cited aggadic totals, without substituting other divisions of Psalms. -/

def speech (p : Person) (passages : Nat) := p=«abraham» ∧ passages=175

def praise (p : Person) (songs : Nat) := p=«jacob» ∧ songs=147

def response (p : Person) (replies : Nat) := p=«aaron» ∧ replies=123

theorem unevenSpacing (passages : Nat) (songs : Nat) (replies : Nat) : speech «abraham» passages → praise «jacob» songs → response «aaron» replies → songs*2<passages+replies := by
  unfold speech praise response at *
  grind

theorem bijectionDeficit (passages : Nat) (songs : Nat) (replies : Nat) : speech «abraham» passages → praise «jacob» songs → response «aaron» replies → (passages-songs)+(songs-replies)=52 := by
  unfold speech praise response at *
  grind

end Talmud.PatriarchalCounts
