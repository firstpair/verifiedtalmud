import VerifiedTalmud.Catalog
/-! 35b:5. The flags record that the place was first called Kidon and later Nakhon. Both verses are then correct. The first flag selects the verse in Chronicles, the second the earlier name. Chronicles has Kidon, the earlier name; Samuel has Nakhon, the later one. -/
namespace Talmud.KidonAtFirstNakhonAtTheEnd
open Catalog

def words : List String := ["כתיב", "(דברי", "הימים", "א", "יג,", "ט)", "כידון", "וכתיב", "(שמואל", "ב", "ו,", "ו)", "נכון", "אמר", "רבי", "יוחנן", "בתחלה", "כידון", "ולבסוף", "נכון"]

abbrev reconciled (kidonFirst nakhonLater : Bool) := kidonFirst && nakhonLater
abbrev verseMatches (chronicles earlier : Bool) := chronicles == earlier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 4 = ["אמר", "רבי", "יוחנן", "בתחלה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 4 = ["בתחלה", "כידון", "ולבסוף", "נכון"]) ∧
    (reconciled a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 2 = ["ולבסוף", "נכון"]) ∧
    (verseMatches c e = true ↔ (c = true ∧ e = true) ∨ (c = false ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.KidonAtFirstNakhonAtTheEnd
