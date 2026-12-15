import VerifiedTalmud.Catalog
/-! 42b:4. The flags mark that he was absent from the study hall and that he asked a colleague. Rabbi Elazar (ben Pedat) missed the study hall and asked Rabbi Asi what was said; rabbi-assi is the catalog entry used for Rabbi Asi. Rabbi Yoḥanan rules with Rabbi Yosei, the Tanna Rabbi Yose ben Ḥalafta; anyone the model marks as followed is he. -/
namespace Talmud.ElazarAsksAsiWhatWasSaid
open Catalog

def words : List String := ["ר'", "אלעזר", "לא", "על", "לבי", "מדרשא", "אשכחיה", "לר'", "אסי", "אמר", "ליה", "מאי", "אמור", "רבנן", "בבי", "מדרשא", "אמר", "ליה", "הכי", "א\"ר", "יוחנן", "הלכה", "כר'", "יוסי"]

abbrev askedColleague (absent asked : Bool) : Bool := absent && asked
abbrev followed (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-assi» then decide ((words.drop 8).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 1 = ["יוסי"]) else
  false

theorem textualCase (a q : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 5 = ["לא", "על", "לבי", "מדרשא", "אשכחיה"]) ∧
    (askedColleague a q = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases q <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 3 = ["הלכה", "כר'", "יוסי"]) ∧
    (∀ p : Person, followed p = true → p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ElazarAsksAsiWhatWasSaid
