import VerifiedTalmud.Catalog
/-! 134b:6–7. The first flag marks that he could divorce her; the second his claim. Rav Yehuda, written א״ר יהודה, is not named. The first flag marks that he could divorce her; the second his statement that he did. -/
namespace Talmud.CredibleSinceHeCouldDivorce
open Catalog

def paragraph6 : List String := ["אלא", "אי", "אתמר", "הכי", "איתמר", "א\"ר", "יהודה", "אמר", "שמואל", "מפני", "מה", "אמרו", "זה", "בני", "נאמן", "הואיל", "ובידו", "לגרשה"]
def paragraph7 : List String := ["אמר", "רב", "יוסף", "השתא", "דאמרת", "אמרינן", "הואיל", "בעל", "שאמר", "גרשתי", "את", "אשתי", "נאמן", "הואיל", "ובידו", "לגרשה"]

def words : List String := paragraph6 ++ paragraph7
abbrev sonClaimCredible (couldDivorce claimsSon : Bool) := couldDivorce && claimsSon
abbrev divorceClaimCredible (couldDivorce saysDivorced : Bool) := couldDivorce && saysDivorced

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["אמר", "שמואל", "מפני"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 4 = ["אמר", "רב", "יוסף", "השתא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 9 = ["מפני", "מה", "אמרו", "זה", "בני", "נאמן", "הואיל", "ובידו", "לגרשה"]) ∧
    (sonClaimCredible true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 6 = ["בעל", "שאמר", "גרשתי", "את", "אשתי", "נאמן"]) ∧
    (divorceClaimCredible true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CredibleSinceHeCouldDivorce
