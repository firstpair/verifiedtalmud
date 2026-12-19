import VerifiedTalmud.Catalog
/-! 40a:15–16. Caesarean. Simple from simple. -/
namespace Talmud.CaesareanFromAdamOrFirstborn
open Catalog

def paragraph15 : List String := ["ולגמר", "לידה", "לידה", "מאדם", "מה", "התם", "יוצא", "דופן", "אף", "כאן", "יוצא", "דופן"]
def paragraph16 : List String := ["מסתברא", "מבכור", "הוה", "ליה", "למילף", "שכן", "אמו", "מאמו", "אדרבה", "מאדם", "הוה", "ליה", "למילף", "שכן", "פשוט", "מפשוט"]

def words : List String := paragraph15 ++ paragraph16
abbrev derive4127 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["לידה", "לידה", "מאדם", "מה", "התם", "יוצא", "דופן"]) ∧
    (derive4127 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 8 = ["אדרבה", "מאדם", "הוה", "ליה", "למילף", "שכן", "פשוט", "מפשוט"]) ∧
    (derive4127 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaesareanFromAdamOrFirstborn
