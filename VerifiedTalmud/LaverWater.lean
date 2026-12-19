import VerifiedTalmud.Catalog
/-! 22b:1–2. Tannaim disagree. Spring water. -/
namespace Talmud.LaverWater
open Catalog

def paragraph1 : List String := ["יצאו", "מי", "כיור", "שיש", "להם", "שם", "לווי", "אלא", "לאו", "דראויין", "למי", "כיור", "אלמא", "מים", "חיים", "נינהו"]
def paragraph2 : List String := ["תנאי", "היא", "דאמר", "ר'", "יוחנן", "מי", "כיור", "ר'", "ישמעאל", "אומר", "מי", "מעין", "הן", "וחכמים", "אומרים", "שאר", "מימות", "הן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev disputed3924 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["דאמר", "ר'", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 23).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 7 = ["תנאי", "היא", "דאמר", "ר'", "יוחנן", "מי", "כיור"]) ∧
    (disputed3924 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 6 = ["ר'", "ישמעאל", "אומר", "מי", "מעין", "הן"]) ∧
    (disputed3924 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaverWater
