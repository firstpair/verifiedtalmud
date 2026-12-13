import VerifiedTalmud.Catalog
import VerifiedTalmud.PropheticText
/-! 71b:9. The twenty-nine words beginning with Rav Ḥisda in Yoma reproduce the earlier citation exactly. The source identified there is Ezekiel, while Moses is explicitly contrasted with him. Rav Ashi’s reply places the oral tradition before its scriptural support. The earlier proof identifies the cited prophet uniquely even when the oral teaching precedes the verse. -/
namespace Talmud.YomaEzekielsSupport
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אשי", "הא", "מקמי", "דאתי", "יחזקאל", "מאן", "אמרה", "ולטעמיך", "הא", "דאמר", "רב", "חסדא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "מדברי", "יחזקאל", "בן", "בוזי", "למדנו", "(יחזקאל", "מד,", "ט)", "כל", "בן", "נכר", "ערל", "לב", "וערל", "בשר", "לא", "יבא", "אל", "מקדשי", "(לשרתני)", "הא", "מקמי", "דאתי", "יחזקאל", "מאן", "אמרה", "אלא", "גמרא", "גמירי", "לה", "ואתא", "יחזקאל", "ואסמכה", "אקרא", "הכא", "נמי", "גמרא", "גמירי", "לה", "ואתא", "יחזקאל", "ואסמכה", "אקרא"]

def report := (words.drop 13).take 29
def previous := PropheticText.clause.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 13).take 2 = ["רב", "חסדא"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["משה"]) else
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["יחזקאל"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «moses» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 14 = ["רב", "חסדא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "מדברי", "יחזקאל", "בן", "בוזי", "למדנו"]) ∧
    (report = previous ∧ report.length = 29 ∧ PropheticText.learnedHere «rav-chisda» «ezekiel» ∧ ¬ PropheticText.learnedHere «rav-chisda» «moses») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,by decide,PropheticText.contrast.1,PropheticText.contrast.2.1⟩

theorem consequence (p : Person) (oral verse : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «moses» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 6 = ["הא", "מקמי", "דאתי", "יחזקאל", "מאן", "אמרה"] ∧
     (words.drop 48).take 8 = ["אלא", "גמרא", "גמירי", "לה", "ואתא", "יחזקאל", "ואסמכה", "אקרא"]) ∧
    (report = previous ∧ (PropheticText.learnedHere «rav-chisda» p ↔ p = «ezekiel») ∧ (oral < verse → ¬ verse ≤ oral)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,PropheticText.identify p,by omega⟩

end Talmud.YomaEzekielsSupport
