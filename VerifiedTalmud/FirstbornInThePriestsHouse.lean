import VerifiedTalmud.Catalog
/-! 8b:4–6. The first flag marks the owner’s house and the second that the priest holds the animal. The first flag marks that both have the same author; the second that they disagree. Assigning them to Rabbi Yoḥanan ben Nuri and Rabbi Akiva removes the contradiction; the model does not say which source belongs to which. -/
namespace Talmud.FirstbornInThePriestsHouse
open Catalog

def paragraph4 : List String := ["לימא", "כתנאי", "בכור", "בבית", "הבעלים", "עושין", "תמורה", "בבית", "הכהן", "אין", "עושין", "תמורה", "רבי", "שמעון", "בן", "אלעזר", "אומר", "כיון", "שבא", "לידי", "כהן", "אין", "עושין", "תמורה"]
def paragraph5 : List String := ["היינו", "תנא", "קמא", "מאי", "לאו", "הכי", "קאמר", "בבית", "כהן", "הוא", "עושה", "תמורה", "ואין", "בעל", "עושה", "תמורה", "אלמא", "אית", "ליה", "לכהן", "זכייה", "בגוויה"]
def paragraph6 : List String := ["לא", "קשיא", "הא", "רבי", "יוחנן", "בן", "נורי", "הא", "רבי", "עקיבא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev substitutes (inOwnerHouse priestHolds : Bool) := inOwnerHouse && !priestHolds
abbrev contradiction (sameAuthor disagree : Bool) := sameAuthor && disagree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 12).take 5 = ["רבי", "שמעון", "בן", "אלעזר", "אומר"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 50).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 53).take 3 = ["הא", "רבי", "עקיבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 10 = ["בכור", "בבית", "הבעלים", "עושין", "תמורה", "בבית", "הכהן", "אין", "עושין", "תמורה"]) ∧
    (substitutes o true = false ∧ substitutes true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 10 = ["לא", "קשיא", "הא", "רבי", "יוחנן", "בן", "נורי", "הא", "רבי", "עקיבא"]) ∧
    (contradiction false d = false ∧ contradiction true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FirstbornInThePriestsHouse
