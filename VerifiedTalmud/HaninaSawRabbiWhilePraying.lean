import VerifiedTalmud.Catalog
/-! 24a:23. Rabbi Ḥanina (bar Ḥama) reports what he saw Rabbi, Rabbi Yehuda HaNasi, do; anyone the model marks as the one seen is Rabbi. The paragraph lists belching, yawning, sneezing and spitting, one each. -/
namespace Talmud.HaninaSawRabbiWhilePraying
open Catalog

def words : List String := ["ואמר", "ר'", "חנינא", "אני", "ראיתי", "את", "רבי", "שגיהק", "ופיהק", "ונתעטש", "ורק"]

abbrev sawPraying (p : Person) : Bool := decide (p = «rabi»)
abbrev seenActs (belch yawn sneeze spit : Nat) : Nat := belch + yawn + sneeze + spit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 1 = ["חנינא"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 4 = ["אני", "ראיתי", "את", "רבי"]) ∧
    (∀ p : Person, sawPraying p = true → p = «rabi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 4 = ["שגיהק", "ופיהק", "ונתעטש", "ורק"]) ∧
    (seenActs 1 1 1 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninaSawRabbiWhilePraying
