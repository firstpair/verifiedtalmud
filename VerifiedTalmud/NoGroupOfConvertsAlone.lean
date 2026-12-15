import VerifiedTalmud.Catalog
/-! 91b:12. The flag marks a group made entirely of converts, which Rabbi Yoḥanan forbids. Rabbi Yaakov, who reports it, is left unnamed: several sages share the name. The first flag marks a group of converts only, the second that they are overly meticulous. Together they may disqualify the offering needlessly. -/
namespace Talmud.NoGroupOfConvertsAlone
open Catalog

def words : List String := ["א\"ר", "יעקב", "א\"ר", "יוחנן", "אין", "עושין", "חבורה", "שכולה", "גרים", "שמא", "ידקדקו", "בו", "ויביאוהו", "לידי", "פסול:"]

abbrev allowed (allConverts : Bool) : Bool := !allConverts
abbrev risk (converts meticulous : Bool) : Bool := converts && meticulous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["אין", "עושין", "חבורה", "שכולה", "גרים"]) ∧
    (allowed c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["שמא", "ידקדקו", "בו", "ויביאוהו"]) ∧
    (risk c m = true ↔ c = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.NoGroupOfConvertsAlone
