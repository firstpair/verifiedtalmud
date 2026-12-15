import VerifiedTalmud.Catalog
/-! 65a:1. He may spread them in the sun, but not before the people. The flags are drying in the sun, before the people, and the stricter view. They forbid even that. Rabbi Eliezer is taken to be Rabbi Eliezer ben Hyrcanus and Rabbi Shimon to be Rabbi Shimon bar Yoḥai, the Tannaim of the Mishnah. -/
namespace Talmud.SpreadingWetClothesInTheSun
open Catalog

def words : List String := ["שוטחן", "בחמה", "אבל", "לא", "כנגד", "העם", "רבי", "אליעזר", "ורבי", "שמעון", "אוסרין:"]

abbrev mayDry (inSun beforePeople strict : Bool) : Bool := inSun && !beforePeople && !strict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["רבי", "אליעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["שוטחן", "בחמה", "אבל", "לא", "כנגד", "העם"]) ∧
    (mayDry true false false = true ∧ mayDry true true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["רבי", "אליעזר", "ורבי", "שמעון"]) ∧
    (mayDry i b true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

end Talmud.SpreadingWetClothesInTheSun
