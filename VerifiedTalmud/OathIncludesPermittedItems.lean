import VerifiedTalmud.Catalog
/-! 73b:19. Rav, Shmuel and Rabbi Yoḥanan describe an oath combining permitted and forbidden items. Starting with a forbidden item, the least additional nonempty permitted class suffices for this inclusion condition. Among scopes containing both classes, exactly two items force a unique distribution of one item from each. -/
namespace Talmud.OathIncludesPermittedItems
open Catalog

def words : List String := ["והוינן", "בה", "אמאי", "חייב", "מושבע", "ועומד", "מהר", "סיני", "הוא", "רב", "ושמואל", "ורבי", "יוחנן", "דאמרי", "בכולל", "דברים", "המותרים", "עם", "דברים", "האסורין"]

def inclusive (allowed forbidden : Nat) := 0 < allowed ∧ 0 < forbidden

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["מושבע", "ועומד", "מהר", "סיני", "הוא"] ∧
     (words.drop 14).take 6 = ["בכולל", "דברים", "המותרים", "עם", "דברים", "האסורין"]) ∧
    (inclusive a (b+1) ↔ 1 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 6 = ["בכולל", "דברים", "המותרים", "עם", "דברים", "האסורין"]) ∧
    ((inclusive a b ∧ a + b = 2) ↔ a = 1 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive
  omega

end Talmud.OathIncludesPermittedItems
