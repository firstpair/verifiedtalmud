import VerifiedTalmud.Catalog
/-! 12a:13–14. In the morning, opening with “Who creates light” and ending with “Who brings on evenings” does not fulfill the obligation; the reverse does. The flags mark the morning prayer and an ending of “Who creates light”. In the evening it is the opposite: an ending of “Who brings on evenings” fulfills the obligation whatever the opening; everything follows the conclusion. -/
namespace Talmud.MorningAndEveningOpenings
open Catalog

def paragraph13 : List String := ["ת\"ש", "שחרית", "פתח", "ביוצר", "אור", "וסיים", "במעריב", "ערבים", "לא", "יצא", "פתח", "במעריב", "ערבים", "וסיים", "ביוצר", "אור", "יצא"]
def paragraph14 : List String := ["ערבית", "פתח", "במעריב", "ערבים", "וסיים", "ביוצר", "אור", "לא", "יצא", "פתח", "ביוצר", "אור", "וסיים", "במעריב", "ערבים", "יצא"]

def words : List String := paragraph13 ++ paragraph14
abbrev fulfilled (morning endedYotzer : Bool) : Bool := morning == endedYotzer

theorem textualCase  :
    ((words.drop 1).take 9 = ["שחרית", "פתח", "ביוצר", "אור", "וסיים", "במעריב", "ערבים", "לא", "יצא"]) ∧
    (fulfilled true true = true ∧ fulfilled true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 9 = ["ערבית", "פתח", "במעריב", "ערבים", "וסיים", "ביוצר", "אור", "לא", "יצא"]) ∧
    (fulfilled false false = true ∧ fulfilled false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MorningAndEveningOpenings
