import VerifiedTalmud.Catalog
/-! 18b:7–8. The first flag says the subject of the testimony is a king; the second that the High Priest’s dignity is kept. The mishna rules that no one testifies about a king, so Rav Yosef’s first reading fails. Rabbi Zeira answers that the High Priest testifies about the son of a king, who is a commoner, so only the question of dignity remains. -/
namespace Talmud.HighPriestTestifiesForAKingsSon
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יוסף", "מעיד", "למלך", "והתנן", "לא", "דן", "ולא", "דנין", "אותו", "לא", "מעיד", "ולא", "מעידין", "אותו", "אלא", "א\"ר", "זירא", "מעיד", "לבן", "מלך", "בן", "מלך", "הדיוט", "הוא"]
def paragraph8 : List String := ["אלא", "מעיד", "בפני", "המלך", "והא", "אין", "מושיבין", "מלך", "בסנהדרין", "משום", "יקרא", "דכהן", "גדול", "אתא", "ויתיב", "מקבלי", "ניהלי", "לסהדותיה", "קאי", "הוא", "ואזיל", "ומעיינינא", "ליה", "אנן", "בדיניה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayTestifyAbout (isKing dignityKept : Bool) : Bool := !isKing && dignityKept

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "מעיד"]) else
  if p = «rav-zera» then decide ((words.drop 18).take 4 = ["זירא", "מעיד", "לבן", "מלך"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 11).take 5 = ["לא", "מעיד", "ולא", "מעידין", "אותו"]) ∧
    (mayTestifyAbout true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 22).take 4 = ["בן", "מלך", "הדיוט", "הוא"]) ∧
    (mayTestifyAbout false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HighPriestTestifiesForAKingsSon
