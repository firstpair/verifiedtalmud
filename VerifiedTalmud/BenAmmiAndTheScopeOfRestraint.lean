import VerifiedTalmud.Catalog
/-! 11a:1. Rabbi Hiyya bar Abba reports Rabbi Yohanan’s comparison from 10b:19. Use Moab and Ben Ammi for their descendants, distinguishing war from lesser harassment in this reading. Continue the same report. The younger daughter’s discreet naming is connected to the additional restraint. This tests inclusion within the two cases alone. -/
namespace Talmud.BenAmmiAndTheScopeOfRestraint
open Catalog

def words : List String := ["הוא", "דלא", "הא", "צעורי", "צערינהו", "ואילו", "צעירה", "דקרייה", "בן", "עמי", "א\"ל", "(דברים", "ב,", "יט)", "אל", "תצורם", "ואל", "תתגר", "בם", "כלל", "אפילו", "צעורי", "לא"]

abbrev protected1661 (descendant : Person) (war : Bool) := decide (descendant = «ben-ammi») || (decide (descendant = «moab») && war)
def inPassage (p : Person) : Bool := [«ben-ammi»,«moab»,«moses»,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»].contains p

theorem textualCase (w : Bool) :
    (inPassage «ben-ammi» = true ∧
     inPassage «moab» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["צעירה", "דקרייה", "בן", "עמי"] ∧
     (words.drop 14).take 6 = ["אל", "תצורם", "ואל", "תתגר", "בם", "כלל"]) ∧
    (protected1661 «moab» w ≠ protected1661 «ben-ammi» w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «ben-ammi» = true ∧
     inPassage «moab» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["הא", "צעורי", "צערינהו"] ∧
     (words.drop 20).take 3 = ["אפילו", "צעורי", "לא"]) ∧
    ((protected1661 «moab» w = true → protected1661 «ben-ammi» w = true) ∧ protected1661 «ben-ammi» false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BenAmmiAndTheScopeOfRestraint
