import VerifiedTalmud.Catalog
/-! 88a:10. Restrict the comparison to the listed samples. The extension permits fine sand, manure, crushed stone and brick, and fine flax waste. Merely inverting a vessel does not qualify. Compare finely crushed stone with metal filings and flour under the cited baraita. A classification depending only on fineness would have to give them the same result. -/
namespace Talmud.FineMaterialForCoveringBlood
open Catalog

def words : List String := ["תנו", "רבנן", "וכסהו", "יכול", "יכסנו", "באבנים", "או", "יכפה", "עליו", "את", "הכלי", "תלמוד", "לומר", "בעפר", "ואין", "לי", "אלא", "עפר", "מנין", "לרבות", "זבל", "הדק", "וחול", "הדק", "ושחיקת", "אבנים", "ושחיקת", "חרסית", "ונעורת", "פשתן", "דקה"]

def context88bp1 : List String := ["ונסורת", "של", "חרשין", "דקה", "וסיד", "וחרסית", "לבנה", "ומגופה", "שכתשן", "ת\"ל", "וכסהו", "יכול", "שאני", "מרבה", "אף", "זבל", "הגס", "וחול", "הגס", "ושחיקת", "כלי", "מתכות", "ולבנה", "ומגופה", "שלא", "כתשן", "וקמח", "וסובין", "ומורסן", "ת\"ל", "בעפר"]
inductive Material where
  | earth | sand | manure | stone | flax | brick | metal | flour | vessel
  deriving DecidableEq
def cover (fine : Bool) : Material → Bool
  | .earth => true
  | .sand | .manure | .stone | .flax | .brick => fine
  | _ => false

theorem textualCase (m : Material) :
    ((words.drop 3).take 8 = ["יכול", "יכסנו", "באבנים", "או", "יכפה", "עליו", "את", "הכלי"] ∧
     (words.drop 11).take 3 = ["תלמוד", "לומר", "בעפר"] ∧
     (words.drop 20).take 11 = ["זבל", "הדק", "וחול", "הדק", "ושחיקת", "אבנים", "ושחיקת", "חרסית", "ונעורת", "פשתן", "דקה"]) ∧
    (((context88bp1.drop 4).take 5 = ["וסיד", "וחרסית", "לבנה", "ומגופה", "שכתשן"] ∧ (context88bp1.drop 15).take 7 = ["זבל", "הגס", "וחול", "הגס", "ושחיקת", "כלי", "מתכות"]) ∧ (cover false m ≠ cover true m ↔ m = .sand ∨ m = .manure ∨ m = .stone ∨ m = .flax ∨ m = .brick)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 14).take 6 = ["ואין", "לי", "אלא", "עפר", "מנין", "לרבות"] ∧
     (words.drop 22).take 4 = ["וחול", "הדק", "ושחיקת", "אבנים"]) ∧
    (((context88bp1.drop 15).take 7 = ["זבל", "הגס", "וחול", "הגס", "ושחיקת", "כלי", "מתכות"] ∧ (context88bp1.drop 26).take 5 = ["וקמח", "וסובין", "ומורסן", "ת\"ל", "בעפר"]) ∧ (¬ ∃ f : Bool → Bool, f true = cover true .stone ∧ f true = cover true .metal ∧ f true = cover true .flour)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h,g,_⟩
  have eq := h.symm.trans g
  contradiction

end Talmud.FineMaterialForCoveringBlood
