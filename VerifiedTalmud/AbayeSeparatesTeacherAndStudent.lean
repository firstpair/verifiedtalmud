import VerifiedTalmud.Catalog
import VerifiedTalmud.RabbanGamlielOnBloodAndSpittle
/-! 78b:11. Read the answer through 79a:1. Rabbi Yehuda’s own majority ruling and his report in the name of Rabban Gamliel belong to separate authorities. Compare the same-kind majority case. Extend the comparison to the four truth assignments of the imported mixture model. The issue concerns majority within one kind. -/
namespace Talmud.AbayeSeparatesTeacherAndStudent
open Catalog

def words : List String := ["אמר", "אביי", "לא", "קשיא"]

abbrev own1447 (majority : Bool) := majority
abbrev teacher1447 := Talmud.RabbanGamlielOnBloodAndSpittle.nullifies
abbrev opening1447 := Talmud.RabbanGamlielOnBloodAndSpittle.paragraph1.take 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "לא", "קשיא"]) ∧
    (opening1447 = ["הא","דידיה","הא","דרביה"] ∧ own1447 true = true ∧ teacher1447 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 2 = ["לא", "קשיא"]) ∧
    (own1447 m ≠ teacher1447 k m ↔ k = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases m <;> decide

end Talmud.AbayeSeparatesTeacherAndStudent
