import VerifiedTalmud.Catalog

namespace Talmud.LoanVocabulary
open Catalog

/- SOURCE: Shabbat 148a:5–7.
MODELING: Abaye answers the weekday analogy by the special choice of words on Sabbath. Track the distinguishing reminder, not whether anyone actually writes. English paragraphs four to six follow the Hebrew closing formula. -/

def reminder (p : Person) (restricted : Prop) (borrow : Prop) (loan : Prop) := p=abaye ∧ (restricted ∧ borrow ∧ ¬loan)

theorem criterion (restricted : Prop) (borrow : Prop) (loan : Prop) (h : borrow ↔ loan) : ¬reminder abaye restricted borrow loan := by
  unfold reminder at *
  grind

theorem consequence (restricted : Prop) (borrow : Prop) (loan : Prop) : reminder abaye restricted borrow False ∧ ¬reminder abaye restricted borrow loan ↔ restricted ∧ borrow ∧ loan := by
  unfold reminder at *
  grind

end Talmud.LoanVocabulary
