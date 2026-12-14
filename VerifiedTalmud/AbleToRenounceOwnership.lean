import VerifiedTalmud.Catalog
/-! 131b:1. The objection says every hour is its time. The answer relies on the power to declare them ownerless. It is given by Rav Naḥman in the name of Rabbi Yitzḥak, or by Rav Huna son of Rav Yehoshua. -/
namespace Talmud.AbleToRenounceOwnership
open Catalog

def words : List String := ["כל", "שעתא", "ושעתא", "זמניה", "הוא", "אלא", "אמר", "רב", "נחמן", "א\"ר", "יצחק", "ואיתימא", "רב", "הונא", "בריה", "דרב", "יהושע", "הואיל", "ובידו", "להפקירן:"]

abbrev fitNow (canRenounce : Bool) := canRenounce
abbrev timeBound (everyHourValid : Bool) := !everyHourValid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 13).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 5 = ["כל", "שעתא", "ושעתא", "זמניה", "הוא"]) ∧
    (timeBound e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 17).take 3 = ["הואיל", "ובידו", "להפקירן:"]) ∧
    (fitNow c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AbleToRenounceOwnership
