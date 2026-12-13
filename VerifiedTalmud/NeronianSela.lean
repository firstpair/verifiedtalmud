import VerifiedTalmud.Catalog
/-! 38a:20. A specific coin and an unqualified coin. -/
namespace Talmud.NeronianSela
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "סלע", "נירונית", "שנינו", "כמקדח", "גדול", "סלע", "סתם", "זוטרא", "ממקדח", "סתם:"]

def scales (p : Person) (nero common large ordinary : Nat) :=
  p = «rav-nachman-b-yaakov» ∧ nero = large ∧ common < ordinary
theorem different (n c l o : Nat) (h : scales «rav-nachman-b-yaakov» n c l o) (order : o ≤ l) : c < n := by
  obtain ⟨_,e,s⟩ := h
  omega
theorem impossible (v l o : Nat) (order : o ≤ l) : ¬ scales «rav-nachman-b-yaakov» v v l o := by
  exact fun h => Nat.lt_irrefl _ (different v v l o h order)

end Talmud.NeronianSela
