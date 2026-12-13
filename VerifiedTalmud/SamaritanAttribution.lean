import VerifiedTalmud.Catalog

namespace Talmud.SamaritanAttribution
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:1:4.
MODELING: Analyze the opening attribution and its attempted rescue by an independent fine-bearing category. Do not decide the closing objection about lineage. -/

def initial (p : Person) (fullStatus : Prop) (fine : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ fullStatus ∧ fine

def competing (p : Person) (fullStatus : Prop) := p=rabi ∧ ¬fullStatus

def rescue (fullStatus : Prop) (fine : Prop) (alternate : Prop) := fine ↔ fullStatus ∨ alternate

theorem whenAttributionFails (fullStatus : Prop) (fine : Prop) (alternate : Prop) : competing rabi fullStatus → rescue fullStatus fine alternate → (fine ↔ alternate) := by
  unfold competing rescue at *
  grind

theorem distinguishingEvidence (fullStatus : Prop) (fine : Prop) (alternate : Prop) : rescue fullStatus fine alternate → ¬alternate → fine → initial «rabban-shimon-b-gamliel-(ii)» fullStatus fine ∧ ¬competing rabi fullStatus := by
  unfold initial competing rescue at *
  grind

end Talmud.SamaritanAttribution
