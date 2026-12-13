import VerifiedTalmud.Catalog

namespace Talmud.VinegarAndWheatCost
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 6:1:5.
MODELING: Use a positive principal and positive additional fifth in common units without assuming a calculation convention. Compare the sages' wheat payment with their stated agreement with Rabbi for vinegar after dipping. -/

def sages (principal : Nat) (fifth : Nat) (wheat : Nat) (vinegar : Nat) := 0<principal ∧ 0<fifth ∧ wheat=principal ∧ vinegar=principal+fifth

def rebbi (p : Person) (principal : Nat) (fifth : Nat) (wheat : Nat) := p=rabi ∧ wheat=principal+fifth

theorem exactDisagreement (principal : Nat) (fifth : Nat) (wheat : Nat) (vinegar : Nat) : sages principal fifth wheat vinegar → ∀ cost : Nat, rebbi rabi principal fifth cost → cost-wheat=fifth ∧ wheat<cost := by
  unfold sages rebbi at *
  grind

theorem agreementAcrossCategories (principal : Nat) (fifth : Nat) (wheat : Nat) (vinegar : Nat) : sages principal fifth wheat vinegar → rebbi rabi principal fifth vinegar ∧ vinegar>wheat := by
  unfold sages rebbi at *
  grind

end Talmud.VinegarAndWheatCost
