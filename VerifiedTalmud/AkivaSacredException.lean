import VerifiedTalmud.Catalog
/-! 17a:5. Compare the position of each occurrence with the two attributions. The first occurrence introduces the scriptural object. The reply to the second invokes sacred offerings. -/
namespace Talmud.AkivaSacredException
open Catalog

def words : List String := ["בשלמא", "לרבי", "ישמעאל", "היינו", "דכתיב", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "אלא", "לרבי", "עקיבא", "מאי", "ושחט", "קדשים", "שאני"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["בשלמא", "לרבי", "ישמעאל"] ∧
     (words.drop 12).take 5 = ["אלא", "לרבי", "עקיבא", "מאי", "ושחט"]) ∧
    (2 < hits.headD 0 ∧ hits.headD 0 < 14 ∧ 14 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["ושחט", "את", "בן", "הבקר"] ∧
     (words.drop 16).take 3 = ["ושחט", "קדשים", "שאני"]) ∧
    (hits.map (fun i => letters (words.getD (i+1) "")) = ["את","קדשים"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaSacredException
