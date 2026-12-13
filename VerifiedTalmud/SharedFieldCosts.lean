import VerifiedTalmud.Catalog

namespace Talmud.SharedFieldCosts
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 9:1:1–3.
MODELING: The agreed services are paid from the common fund. Other hires are charged to the engaging party. Model the gross distributable shares after common expenses, assuming each covers its own further charge. -/

def sharedFieldCosts (gross : Nat) (common : Nat) (owner : Nat) (worker : Nat) (ownFee : Nat) (laborFee : Nat) := gross=common+owner+ownFee+worker+laborFee

theorem criterion (gross : Nat) (common : Nat) (owner : Nat) (worker : Nat) (ownFee : Nat) (laborFee : Nat) (h : sharedFieldCosts gross common owner worker ownFee laborFee) : owner+worker=gross-(common+ownFee+laborFee) := by
  unfold sharedFieldCosts at *
  grind

theorem consequence (gross : Nat) (common : Nat) (owner : Nat) (worker : Nat) (ownFee : Nat) (laborFee : Nat) (h : sharedFieldCosts gross common owner worker ownFee laborFee) : sharedFieldCosts gross (common+ownFee) owner worker 0 laborFee := by
  unfold sharedFieldCosts at *
  grind

end Talmud.SharedFieldCosts
