import VerifiedTalmud.Catalog
/-! 43b:8. The aligned discussion distinguishes Rabbi Yehuda’s position about entitlement from the open question about the lien. Compare a sale after betrothal but before marriage. Hold other requirements for collection fixed. The comparison tests timing alone without choosing a ruling. -/
namespace Talmud.WhenTheKetubaLienBegins
open Catalog

def words : List String := ["ומיגבא", "מאימת", "גביא"]

abbrev reached646 (start sale : Nat) := start ≤ sale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 1 = ["ומיגבא"]) else
  false

theorem textualCase (b m s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ומיגבא", "מאימת", "גביא"]) ∧
    ((reached646 b s ∧ ¬ reached646 m s) ↔ b ≤ s ∧ s < m) := by
  refine ⟨by decide, ?_⟩
  unfold reached646
  omega

theorem consequence (b m s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ומיגבא", "מאימת", "גביא"]) ∧
    (b ≤ m → m ≤ s → reached646 b s ∧ reached646 m s) := by
  refine ⟨by decide, ?_⟩
  unfold reached646
  omega

end Talmud.WhenTheKetubaLienBegins
