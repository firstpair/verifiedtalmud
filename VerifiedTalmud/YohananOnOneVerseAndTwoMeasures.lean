import VerifiedTalmud.Catalog
/-! 97a:13. Yohanan introduces both readings with one reference to the altar measurements in Ezekiel 43:13. Use handbreadths throughout. This compares the measurements without deciding which portions of the altar use each. -/
namespace Talmud.YohananOnOneVerseAndTwoMeasures
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "ושניהם", "מקרא", "אחד", "דרשו", "(יחזקאל", "מג,", "יג)", "ואלה", "מדות", "המזבח", "באמות", "אמה", "אמה", "וטופח"]

abbrev long121 (base : Nat) := base + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבי", "יוחנן", "ושניהם", "מקרא", "אחד", "דרשו"] ∧
     (words.drop 7).take 7 = ["(יחזקאל", "מג,", "יג)", "ואלה", "מדות", "המזבח", "באמות"]) ∧
    (words[3]? = some "ושניהם" ∧ words[5]? = some "אחד" ∧ words[12]? = some "המזבח") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 14).take 3 = ["אמה", "אמה", "וטופח"]) ∧
    (k * long121 n = k * n + k) := by
  refine ⟨by decide, ?_⟩
  simp [long121, Nat.mul_add]

end Talmud.YohananOnOneVerseAndTwoMeasures
