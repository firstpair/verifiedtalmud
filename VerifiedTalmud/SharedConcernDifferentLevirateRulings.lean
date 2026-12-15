import VerifiedTalmud.Catalog
/-! 42b:13. Use the aligned identification of the two baraitot about the widow. True selects Rabbi Eliezer and false Rabbi Akiva. Vary a single shared concern about congenital status. Assume no other impediment. -/
namespace Talmud.SharedConcernDifferentLevirateRulings
open Catalog

def words : List String := ["לא", "דכ\"ע", "אמרינן", "הואיל", "ואישתני", "אישתני", "הא", "ר\"א", "והא", "ר\"ע"]

abbrev permits (eliezer concern : Bool) := !concern || eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["ר\"א"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["לא", "דכ\"ע", "אמרינן", "הואיל", "ואישתני", "אישתני"] ∧
     (words.drop 6).take 4 = ["הא", "ר\"א", "והא", "ר\"ע"]) ∧
    (permits e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 7 = ["הואיל", "ואישתני", "אישתני", "הא", "ר\"א", "והא", "ר\"ע"]) ∧
    (permits true c ≠ permits false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SharedConcernDifferentLevirateRulings
