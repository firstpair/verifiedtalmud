import VerifiedTalmud.Catalog
/-! 82b:4. Use the aligned two-way choice between a generous and a restrictive sale. Exclude Rabbi Akiva’s reading as stated. A personal preference is independent of the textual attribution. Exhibit a compatible attribution for either preference. -/
namespace Talmud.TheMishnaAndRabbiAkivasSeller
open Catalog

def words : List String := ["א\"ל", "לא", "מתוקמא", "מתני'", "כר'", "עקיבא"]

inductive View where | akiva | sages deriving DecidableEq
abbrev compatible (mishna : View) := mishna ≠ .akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 2 = ["כר'", "עקיבא"]) else
  false

theorem textualCase (m : View) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 5 = ["לא", "מתוקמא", "מתני'", "כר'", "עקיבא"]) ∧
    (compatible m ↔ m = .sages) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : View) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 5 = ["לא", "מתוקמא", "מתני'", "כר'", "עקיבא"]) ∧
    (∃ m, compatible m ∧ (p = .akiva → p ≠ m)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> exact ⟨.sages, by decide⟩

end Talmud.TheMishnaAndRabbiAkivasSeller
