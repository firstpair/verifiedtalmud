import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 3:9:2. The one-handbreadth threshold and Yannai’s extension statement.
MODEL: Condition on undisturbed use. Model extension by increasing one dimension while retaining qualifying breadth.
-/
namespace Talmud.ExtensionRight
open Catalog

def mayExtend (v : Person) (width unit old target : Nat) :=
  v=«rabbi-yannai» ∧ unit≤width ∧ old≤target

theorem universal (u w l : Nat) :
    (∀ k, mayExtend «rabbi-yannai» w u l (l+k)) ↔ u≤w := by
  simp [mayExtend]

theorem lengthAlone (u : Nat) (h : 0<u) (l t : Nat) (k : l≤t) :
    mayExtend «rabbi-yannai» u u l t ∧ ¬mayExtend «rabbi-yannai» (u-1) u l t := by
  simp [mayExtend]; omega

end Talmud.ExtensionRight
