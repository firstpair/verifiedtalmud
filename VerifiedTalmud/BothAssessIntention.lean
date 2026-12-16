import VerifiedTalmud.Catalog
/-! 56a:1. The aligned text identifies the pair as Rav and Rabbi Natan. The predicate enumerates the two speakers in this exchange only. Both assess intention, so that fact alone cannot identify who follows Rabbi Elazar ben Azarya. -/
namespace Talmud.BothAssessIntention
open Catalog

def words : List String := ["אלא", "תרוייהו", "אזלי", "בתר", "אומדנא"]

abbrev assesses653 (p : Person) := p = «rav» ∨ p = «rabbi-natan-habavli»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["אלא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 1).take 1 = ["תרוייהו"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 5 = ["אלא", "תרוייהו", "אזלי", "בתר", "אומדנא"]) ∧
    (assesses653 «rav» ∧ assesses653 «rabbi-natan-habavli») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 5 = ["אלא", "תרוייהו", "אזלי", "בתר", "אומדנא"]) ∧
    (¬ ∃ p : Person, ∀ q : Person, assesses653 q → q = p) := by
  refine ⟨by decide, ?_⟩
  intro h; obtain ⟨p,hp⟩ := h; have e := (hp «rav» (Or.inl rfl)).trans (hp «rabbi-natan-habavli» (Or.inr rfl)).symm; exact (by decide : «rav» ≠ «rabbi-natan-habavli») e

end Talmud.BothAssessIntention
