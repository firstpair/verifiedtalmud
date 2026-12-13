import VerifiedTalmud.Catalog
/-! 16b:6. Limit the alternatives to the two named teachers. The father occurs in the denial and in the patronymic, yet the precedent is assigned to the son alone. The negative and corrective clauses both end with Yose’s name. The affirmative attribution contains two additional words. -/
namespace Talmud.YoseAndHisSonInTheSepphorisPrecedent
open Catalog

def words : List String := ["ואם", "תאמר", "מעשה", "שנעשה", "בציפורי", "על", "פי", "מי", "נעשה", "לא", "על", "פי", "רבי", "יוסי", "אלא", "על", "פי", "רבי", "ישמעאל", "ברבי", "יוסי"]

def mentioned (p : Person) := p = «rabbi-yose-b-chalafta» ∨ p = «rabbi-yishmael-b-yose»
def attributed (p : Person) := p = «rabbi-yishmael-b-yose»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 17).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 5).take 4 = ["על", "פי", "מי", "נעשה"] ∧
     (words.drop 9).take 5 = ["לא", "על", "פי", "רבי", "יוסי"] ∧
     (words.drop 14).take 7 = ["אלא", "על", "פי", "רבי", "ישמעאל", "ברבי", "יוסי"]) ∧
    (mentioned p ∧ ¬ attributed p ↔ p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  unfold mentioned attributed
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-yishmael-b-yose» := by decide
  grind

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 9).take 5 = ["לא", "על", "פי", "רבי", "יוסי"] ∧
     (words.drop 14).take 7 = ["אלא", "על", "פי", "רבי", "ישמעאל", "ברבי", "יוסי"]) ∧
    (let a := (words.drop 9).take 5; let b := (words.drop 14).take 7; a.getLast? = b.getLast? ∧ a.length + 2 = b.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseAndHisSonInTheSepphorisPrecedent
