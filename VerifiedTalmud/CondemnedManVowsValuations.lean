import VerifiedTalmud.Catalog
/-! 6b:14. The flag says he is being taken to execution; Rabbi Yosei (ben Ḥalafta, in the mishna) says he vows and pledges valuations. The Gemara asks whether the first tanna really said he may not vow; read plainly, for the first tanna a condemned man cannot be valued. -/
namespace Talmud.CondemnedManVowsValuations
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "נודר", "ומעריך", "כו':", "ותנא", "קמא", "מי", "קאמר", "דלא"]

abbrev mayVow (p : Person) (condemned : Bool) : Bool := if p = «rabbi-yose-b-chalafta» then true else !condemned
abbrev firstTannaVows (condemned : Bool) : Bool := !condemned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["רבי", "יוסי", "אומר", "נודר", "ומעריך"]) ∧
    (mayVow «rabbi-yose-b-chalafta» a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["ותנא", "קמא", "מי", "קאמר", "דלא"]) ∧
    (firstTannaVows a = !a ∧ (mayVow «rabbi-yose-b-chalafta» true = true ∧ firstTannaVows true = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CondemnedManVowsValuations
