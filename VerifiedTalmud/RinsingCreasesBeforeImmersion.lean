import VerifiedTalmud.Catalog
/-! 66b:3–4. The first flag marks a creased place and the second that it is fit for water to reach. The first flag marks fitness for mixing and the second actual mixing. Where mixing is possible its absence does not invalidate; where it is impossible it does. -/
namespace Talmud.RinsingCreasesBeforeImmersion
open Catalog

def paragraph3 : List String := ["ואמר", "רבא", "לעולם", "ילמד", "אדם", "בתוך", "ביתו", "שתהא", "אשה", "מדיחה", "בית", "קמטיה", "במים", "מיתיבי", "בית", "הקמטים", "ובית", "הסתרים", "אינן", "צריכין", "לביאת", "מים"]
def paragraph4 : List String := ["נהי", "דביאת", "מים", "לא", "בעינן", "מקום", "הראוי", "לביאת", "מים", "בעינן", "כדר'", "זירא", "דא\"ר", "זירא", "כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "ושאין", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustRinse (crease suitableForWater : Bool) := crease && suitableForWater
abbrev validMixing (fitForMixing mixed : Bool) := fitForMixing || mixed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ואמר", "רבא", "לעולם"]) else
  if p = «rav-zera» then decide ((words.drop 34).take 3 = ["דא\"ר", "זירא", "כל"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 7).take 6 = ["שתהא", "אשה", "מדיחה", "בית", "קמטיה", "במים"]) ∧
    (mustRinse c s = true ↔ (c = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 36).take 7 = ["כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו"]) ∧
    (validMixing true m = true ∧ validMixing false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RinsingCreasesBeforeImmersion
