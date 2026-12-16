import VerifiedTalmud.Catalog
/-! 19a:1. Rabbi Yehuda introduces this clause at the end of 18b. Shabbat gives no patronymic there. The catalog uses the ordinary Rabbi Yehuda convention without importing ben Beteira from Pesachim 21b. Count positive whole days before Passover. The thirtieth day falls inside this special restriction and the thirty-first outside. Other rules on leaven still apply. -/
namespace Talmud.ThirtyDaysForEveryKutah
open Catalog

def words : List String := ["כותח", "הבבלי", "וכל", "מיני", "כותח", "אסור", "למכור", "ל'", "יום", "קודם", "הפסח:"]

abbrev blocked834 (_babylonian : Bool) (days : Nat) := 1 ≤ days ∧ days ≤ 30

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["כותח", "הבבלי"]) else
  false

theorem textualCase (days : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["כותח", "הבבלי", "וכל", "מיני", "כותח"]) ∧
    (blocked834 true days ↔ blocked834 false days) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (kind : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["אסור", "למכור", "ל'", "יום", "קודם", "הפסח:"]) ∧
    (blocked834 kind 30 ∧ ¬ blocked834 kind 31) := by
  refine ⟨by decide, ?_⟩
  unfold blocked834
  omega

end Talmud.ThirtyDaysForEveryKutah
