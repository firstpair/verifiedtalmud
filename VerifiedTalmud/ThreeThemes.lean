import VerifiedTalmud.Catalog
/-! Jerusalem Pesachim 10:4:1. Model the three necessary themes in
Rabban Gamliel's formulation. Passing the mention test alone makes no
claim that someone has fulfilled every obligation of the evening. -/
namespace Talmud.ThreeThemes
open Catalog
inductive Theme | pesach | matza | bitter | other deriving DecidableEq
open Theme
def mentions (p : Person) (xs : List Theme) :=
  p = «rabban-gamliel» ∧ pesach ∈ xs ∧ matza ∈ xs ∧ bitter ∈ xs

theorem contains (xs : List Theme) :
    mentions «rabban-gamliel» xs ↔ ∀ t : Theme, t ≠ other → t ∈ xs := by
  simp [mentions]
  constructor
  · rintro ⟨a,b,c⟩ t; cases t <;> simp_all
  · intro h; exact ⟨h _ (by decide),h _ (by decide),h _ (by decide)⟩

theorem reorder {xs ys : List Theme} (p : xs.Perm ys) :
    mentions «rabban-gamliel» xs ↔ mentions «rabban-gamliel» ys := by
  simp only [mentions,p.mem_iff]

theorem repeat_text (xs : List Theme) :
    mentions «rabban-gamliel» (xs++xs) ↔ mentions «rabban-gamliel» xs := by
  simp [mentions]

theorem split_text (xs ys : List Theme) :
    mentions «rabban-gamliel» (xs++ys) ↔ ∀ t : Theme, t ≠ other → t ∉ xs → t ∈ ys := by
  rw [contains]; simp; grind

theorem shortest (xs : List Theme) (h : mentions «rabban-gamliel» xs) :
    3 ≤ xs.length := by
  by_cases a : 3 ≤ xs.length
  · exact a
  simp [mentions] at h
  match xs with
  | [] | [_] | [_,_] => simp at h <;> grind
  | _::_::_::_ => simp at a

theorem complete (t : Theme) :
    mentions «rabban-gamliel» [pesach,matza,t] ↔ t = bitter := by
  cases t <;> simp [mentions]

theorem forgotten (xs : List Theme) (h : mentions «rabban-gamliel» xs) (t : Theme) :
    mentions «rabban-gamliel» (xs.filter (· != t)) ↔ t = other := by
  simp [mentions] at h
  cases t <;> simp [mentions,h]
end Talmud.ThreeThemes
