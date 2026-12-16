import VerifiedTalmud.Catalog
/-! 52b:17. The aligned English completes the abbreviated quotation. Let the first predicate pick out Jerusalem courtyards and the second mean illuminated by the celebration. The teaching continued on 53a adds a detail about brightness. Illustrate the distinction by taking one unit as visible light and two as a stronger threshold. The figures are illustrative. -/
namespace Talmud.NoUnlitCourtyardInJerusalem
open Catalog

def words : List String := ["ולא", "היה", "חצר", "בירושלים:", "תנא"]

abbrev dark919 (courtyard lit : Nat → Prop) := ∃ x, courtyard x ∧ ¬ lit x

theorem textualCase (court lit : Nat → Prop) :
    ((words.drop 0).take 4 = ["ולא", "היה", "חצר", "בירושלים:"]) ∧
    (¬ dark919 court lit ↔ ∀ x, court x → lit x) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h x hx
    exact Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩)
  · rintro h ⟨x,hx,hn⟩
    exact hn (h x hx)

theorem consequence  :
    ((words.drop 0).take 5 = ["ולא", "היה", "חצר", "בירושלים:", "תנא"]) ∧
    (∃ b : Nat → Nat, (∀ i, 0 < b i) ∧ ¬ (∀ i, 2 ≤ b i)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => 1, fun _ => Nat.zero_lt_succ 0, fun h => (by decide : ¬ 2 ≤ 1) (h 0)⟩

end Talmud.NoUnlitCourtyardInJerusalem
