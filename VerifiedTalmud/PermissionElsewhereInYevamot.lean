import VerifiedTalmud.Catalog
/-! 57a:1. The objection proposes that Rabbi Shimon’s earlier permission depends on eligibility elsewhere. Applying that restriction changes an otherwise unrestricted transfer precisely when the earlier permission holds but the distinguishing condition is absent. Two extensions agree on permission in the earlier case but differ on the case lacking eligibility elsewhere. The earlier decision alone cannot resolve which interpretation is right. -/
namespace Talmud.PermissionElsewhereInYevamot
open Catalog

def words : List String := ["הא", "נמי", "אכלה", "ממאי", "דלמא", "עד", "כאן", "לא", "קאמרי", "רבי", "אלעזר", "ורבי", "שמעון", "התם", "אלא", "דיש", "לו", "להאכיל", "במקום", "אחר", "אבל", "הכא", "דאין", "לו", "להאכיל", "במקום", "אחר", "לא"]

def transfer (sameConditions allowsOriginal : Bool) := sameConditions && allowsOriginal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["דיש", "לו", "להאכיל", "במקום", "אחר"] ∧
     (words.drop 20).take 8 = ["אבל", "הכא", "דאין", "לו", "להאכיל", "במקום", "אחר", "לא"]) ∧
    (transfer e a ≠ a ↔ e = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 2 = ["ממאי", "דלמא"] ∧
     (words.drop 13).take 7 = ["התם", "אלא", "דיש", "לו", "להאכיל", "במקום", "אחר"] ∧
     (words.drop 20).take 8 = ["אבל", "הכא", "דאין", "לו", "להאכיל", "במקום", "אחר", "לא"]) ∧
    (∃ f g : Bool → Bool, f true = true ∧ g true = true ∧ f false ≠ g false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun e => transfer e true, fun _ => true, by decide⟩

end Talmud.PermissionElsewhereInYevamot
