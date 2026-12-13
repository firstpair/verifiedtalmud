import VerifiedTalmud.Catalog

namespace Talmud.FieldDeposit
open Catalog

/- SOURCE: Bava Metzia 77b:12–16.
MODELING: Compare an explicit clause making the remainder a debt with an ordinary partial price payment under Rabban Simeon ben Gamliel. Assume a positive price and positive partial payment. Treat an earnest expressly acquiring only its own value separately under Judah. -/

open Classical in
noncomputable def acquire (p : Person) (urgent written : Prop) (price deposit : Nat) :=
  if p=«rabban-shimon-b-gamliel-(ii)» ∧ (¬urgent ∨ written) then price else deposit

theorem urgency (u : Prop) (a b : Nat) (h : b<a) : (acquire «rabban-shimon-b-gamliel-(ii)» u True a b ≠ acquire «rabban-shimon-b-gamliel-(ii)» u False a b) ↔ u := by
  by_cases i : u <;> simp [acquire,i] <;> omega

theorem gap (u : Prop) (a b : Nat) : acquire «rabban-shimon-b-gamliel-(ii)» u True a b - acquire «rabbi-yehudah-b-ilai» u False a b = a-b := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  simp [acquire,h]

end Talmud.FieldDeposit
