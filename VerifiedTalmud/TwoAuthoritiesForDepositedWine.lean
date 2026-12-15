import VerifiedTalmud.Catalog
/-! 31a:5. Use the aligned identification of the abbreviation as Rabbi Eliezer. Hold the circumstances of the deposit fixed. Separate the two reports by the view followed. Only the two positions named here are considered. -/
namespace Talmud.TwoAuthoritiesForDepositedWine
open Catalog

def words : List String := ["א\"ר", "זירא", "לא", "קשיא", "הא", "ר\"א", "הא", "רבנן"]

inductive Authority where | eliezer | sages deriving DecidableEq
abbrev drinking (a : Authority) := a = .eliezer

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 6 = ["לא", "קשיא", "הא", "ר\"א", "הא", "רבנן"]) ∧
    (drinking .eliezer ∧ ¬ drinking .sages) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Authority) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 4 = ["הא", "ר\"א", "הא", "רבנן"]) ∧
    (drinking a → ¬ drinking b → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  intro ha hb h; exact hb (h ▸ ha)

end Talmud.TwoAuthoritiesForDepositedWine
