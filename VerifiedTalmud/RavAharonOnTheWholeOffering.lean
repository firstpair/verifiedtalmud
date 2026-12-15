import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74b:2. The flags mark the meal offering of a priest and an item that is burned in its entirety. On Rabbi Eliezer’s view every item burned whole is covered, not only the priest’s meal offering. Rav Aharon cites the baraita of Rabbi Eliezer to Ravina; Ravina is not named here because the catalog does not settle which Ravina. On that baraita the priest’s meal offering is not the only item covered. -/
namespace Talmud.RavAharonOnTheWholeOffering
open Catalog

def words : List String := ["אמר", "רב", "אהרן", "לרבינא", "תא", "שמע", "דתניא", "ר'", "אליעזר", "אומר", "כל", "שהוא", "(ויקרא", "ו,", "טז)", "בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו:"]

abbrev coveredBy (eliezerView priestsMeal burnedWhole : Bool) : Bool := burnedWhole && (eliezerView || priestsMeal)
abbrev asker : Person := «rav-aharon»
abbrev baraitaSage : Person := «rabbi-eliezer-b-hyrcanus»

def inPassage (p : Person) : Bool :=
  if p = «rav-aharon» then decide ((words.drop 1).take 2 = ["רב", "אהרן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rav-aharon» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 6 = ["בכליל", "תהיה", "ליתן", "לא", "תעשה", "על"]) ∧
    (coveredBy true p b = b) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-aharon» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "אהרן", "לרבינא", "תא", "שמע"]) ∧
    (asker = «rav-aharon» ∧ baraitaSage = «rabbi-eliezer-b-hyrcanus» ∧ coveredBy true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAharonOnTheWholeOffering
