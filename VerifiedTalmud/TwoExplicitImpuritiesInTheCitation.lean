import VerifiedTalmud.Catalog
/-! 74a:19. Track only the ancestry condition and the two alternatives quoted by Rabbi Yohanan in Rabbi Yishmael’s name. Compare the Mishnah with the named examples among descendants of Aaron. The argument continues on the next page. -/
namespace Talmud.TwoExplicitImpuritiesInTheCitation
open Catalog

def words : List String := ["וכל", "הטמאים", "כו':", "מנא", "הני", "מילי", "א\"ר", "יוחנן", "משום", "ר'", "ישמעאל", "אמר", "קרא", "(ויקרא", "כב,", "ד)", "איש", "איש", "מזרע", "אהרן", "והוא", "צרוע", "או", "זב", "וגו'", "אי", "זהו", "דבר", "ששוה"]

abbrev explicitCase (seed leper zav : Bool) := seed && (leper || zav)
abbrev generalCase (seed leper zav other : Bool) := seed && (leper || zav || other)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 1 = ["ישמעאל"]) else
  if p = «aaron» then decide ((words.drop 19).take 1 = ["אהרן"]) else
  false

theorem textualCase (s l z : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 16).take 8 = ["איש", "איש", "מזרע", "אהרן", "והוא", "צרוע", "או", "זב"]) ∧
    (explicitCase s l z = explicitCase s z l) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> cases z <;> decide

theorem consequence (s l z o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 2 = ["וכל", "הטמאים"] ∧
     (words.drop 16).take 8 = ["איש", "איש", "מזרע", "אהרן", "והוא", "צרוע", "או", "זב"]) ∧
    (generalCase s l z o ≠ explicitCase s l z ↔ s = true ∧ l = false ∧ z = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> cases z <;> cases o <;> decide

end Talmud.TwoExplicitImpuritiesInTheCitation
