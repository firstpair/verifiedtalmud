import VerifiedTalmud.Catalog
/-! 41a:2. Either answer is consistent with what he saw of Rabbi Abbahu. A true flag means the teaching of Rabbi Eliezer forbids the act. The inference assumes Rabbi Abbahu acted in accordance with it. -/
namespace Talmud.ZeiraUncertainObservation
open Catalog

def words : List String := ["וא\"ר", "זירא", "אנא", "חזיתיה", "לר'", "אבהו", "שהניח", "ידיו", "כנגד", "פניו", "של", "מטה", "ולא", "ידענא", "אי", "נגע", "אי", "לא", "נגע", "פשיטא", "דלא", "נגע", "דתניא", "ר'", "אליעזר", "אומר", "כל", "האוחז", "באמה", "ומשתין", "כאילו", "מביא", "מבול", "לעולם"]

abbrev touched (forbidden : Bool) := !forbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 5).take 1 = ["אבהו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["אליעזר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 7 = ["ולא", "ידענא", "אי", "נגע", "אי", "לא", "נגע"]) ∧
    (touched f = true ∨ touched f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 8 = ["כל", "האוחז", "באמה", "ומשתין", "כאילו", "מביא", "מבול", "לעולם"]) ∧
    (touched f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ZeiraUncertainObservation
