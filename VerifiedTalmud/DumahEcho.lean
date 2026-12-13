import VerifiedTalmud.Catalog
/-! SOURCE Sanhedrin 94a:8. Compare the two occurrences of the watchman’s question in Yoḥanan’s interpretation. The name is scoped to the angel in this passage. -/
namespace Talmud.DumahEcho
open Catalog

def verse : List String := ["שומר", "מה", "מלילה", "שומר", "מה", "מליל"]
def appeal : List String := ["שומר", "מה", "מלילה", "שומר", "מה", "מליל"]

def address (interpreter : Person) (words : List String) :=
  interpreter = «rabbi-yochanan-b-napacha» ∧ (words = verse ∨ words = appeal)
theorem fixed (ws : List String) (h : address «rabbi-yochanan-b-napacha» ws) :
    ws.take 3 = ["שומר","מה","מלילה"] ∧ ws.drop 3 = ["שומר","מה","מליל"] := by
  rcases h.2 with rfl|rfl <;> decide
theorem unique (x y : List String) (a : address «rabbi-yochanan-b-napacha» x) (b : address «rabbi-yochanan-b-napacha» y) :
    x = y := by
  have u := fixed x a
  have v := fixed y b
  calc
    x = x.take 3 ++ x.drop 3 := (List.take_append_drop 3 x).symm
    _ = y.take 3 ++ y.drop 3 := by rw [u.1,u.2,v.1,v.2]
    _ = y := List.take_append_drop 3 y
theorem variant : verse.take 3 ≠ verse.drop 3 ∧ (verse.take 3).take 2 = (verse.drop 3).take 2 := by decide

end Talmud.DumahEcho
