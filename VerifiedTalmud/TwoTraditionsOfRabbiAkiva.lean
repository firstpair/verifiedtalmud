import VerifiedTalmud.Catalog
/-! 38b:3–5. The flags mark the two directions of the comparison: seduction like rape, and rape like seduction. The first flag marks that both statements come from one tradition and the second that they differ. Two tannaim transmitted his view differently. -/
namespace Talmud.TwoTraditionsOfRabbiAkiva
open Catalog

def paragraph3 : List String := ["ורבי", "יוסי", "הגלילי", "האי", "סברא", "מנא", "ליה", "נפקא", "ליה", "מדתניא", "(שמות", "כב,", "טז)", "כסף", "ישקול", "כמוהר", "הבתולות", "שיהא", "זה", "כמוהר", "הבתולות", "ומוהר", "הבתולות", "כזה"]
def paragraph4 : List String := ["קשיא", "דר\"ע", "אדר'", "עקיבא", "תרי", "תנאי", "ואליבא", "דר\"ע"]
def paragraph5 : List String := ["בשלמא", "ר\"ע", "דמתני'", "לא", "אתיא", "ג\"ש", "ומפקא", "ליה", "לקרא", "מפשטיה", "לגמרי", "אלא", "לר\"ע", "דברייתא", "אתיא", "גזירה", "שוה", "ומפקא", "מפשטיה", "לגמרי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev twoWay (seductionLikeRape rapeLikeSeduction : Bool) := seductionLikeRape && rapeLikeSeduction
abbrev contradiction (sameTradition differ : Bool) := sameTradition && differ

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 26).take 2 = ["אדר'", "עקיבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 7 = ["שיהא", "זה", "כמוהר", "הבתולות", "ומוהר", "הבתולות", "כזה"]) ∧
    (twoWay a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 28).take 4 = ["תרי", "תנאי", "ואליבא", "דר\"ע"]) ∧
    (contradiction false d = false ∧ contradiction true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoTraditionsOfRabbiAkiva
