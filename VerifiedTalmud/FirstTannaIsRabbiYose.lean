import VerifiedTalmud.Catalog
/-! 23a:8–9. The first flag says the man ate one of the two pieces, the second that he knows which; each eater who does not know brings a provisional guilt offering, as Rava says Rabbi Yose holds. The flag says the case is two people who each ate one piece. Rav Naḥman answers Rava that the first tanna is Rabbi Yose, whom the baraita quotes. -/
namespace Talmud.FirstTannaIsRabbiYose
open Catalog

def paragraph8 : List String := ["גמ׳", "א\"ל", "רבא", "לרב", "נחמן", "לרבי", "יוסי", "חטאת", "הוא", "דלא", "מייתו", "שניהן", "הא", "אשם", "תלוי", "מייתו", "שניהם", "היינו", "ת\"ק"]
def paragraph9 : List String := ["וכ\"ת", "חתיכה", "משתי", "חתיכות", "איכא", "בינייהו", "והתניא", "רבי", "יוסי", "אומר", "זה", "מביא", "אשם", "תלוי", "וזה", "מביא", "אשם", "תלוי", "א\"ל", "הא", "קמ\"ל", "דמאן", "ת\"ק", "ר'", "יוסי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev ashamTalui (ateOne knowsWhich : Bool) : Bool := ateOne && !knowsWhich
abbrev anonymousTanna (p : Person) (twoEaters : Bool) : Bool := decide (p = «rabbi-yose-b-chalafta») && twoEaters

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["לרב", "נחמן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 26).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 5 = ["הא", "אשם", "תלוי", "מייתו", "שניהם"]) ∧
    (ashamTalui a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 7 = ["רבי", "יוסי", "אומר", "זה", "מביא", "אשם", "תלוי"]) ∧
    (anonymousTanna «rabbi-yose-b-chalafta» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstTannaIsRabbiYose
