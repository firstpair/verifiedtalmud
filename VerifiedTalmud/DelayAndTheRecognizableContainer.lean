import VerifiedTalmud.Catalog
/-! 27b:4, 27b:12. For Rabbi Zeira’s reply take immediacy as a supplied condition. Rabbi Natan later gives one measure of delay. Without special identification, a direction alone no longer suffices after that limit. Treat the specified tie, ring or location among the owner’s effects as identifying evidence. For this recovery test they supply a route independent of immediacy. -/
namespace Talmud.DelayAndTheRecognizableContainer
open Catalog

def paragraph4 : List String := ["אמר", "לך", "מי", "קתני", "אם", "אמר", "תנו", "נותנין", "ואפילו", "לזמן", "מרובה", "דלמא", "אם", "אמר", "תנו", "נותנין", "כדקי\"ל", "לאלתר"]
def paragraph12 : List String := ["מצאו", "קשור", "בכיס", "בארנקי", "ובטבעת"]
def context27bp3 : List String := ["בשלמא", "דרבה", "לא", "אמר", "כר'", "זירא", "מתני'", "אלימא", "ליה", "לאקשויי", "אלא", "רבי", "זירא", "מאי", "טעמא", "לא", "אמר", "כרבה"]
def context27bp10 : List String := ["ואם", "לאו", "פסול:", "ת\"ר", "איזהו", "שלא", "לאלתר", "רבי", "נתן", "אומר", "ששהה", "כדי", "שתעבור", "שיירא", "ותשרה", "ר\"ש", "בן", "אלעזר", "אומר", "כדי", "שיהא", "אדם", "עומד", "ורואה", "שלא", "עבר", "שם", "אדם", "ויש", "אומרים", "שלא", "שהה", "אדם", "שם", "רבי", "אומר", "כדי", "לכתוב", "את", "הגט", "רבי", "יצחק", "אומר", "כדי", "לקרותו", "אחרים", "אומרים", "כדי", "לכותבו", "ולקרותו"]
def context28ap1 : List String := ["או", "שמצאו", "בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר"]
def words : List String := paragraph4 ++ paragraph12

def evidence (instruction immediate secure : Bool) := (instruction && immediate) || secure

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context27bp3.drop 12).take 3 = ["זירא", "מאי", "טעמא"]) else
  if p = «rabbi-natan-habavli» then decide ((context27bp10.drop 7).take 3 = ["רבי", "נתן", "אומר"]) else
  false

theorem qualification (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 9 = ["מי", "קתני", "אם", "אמר", "תנו", "נותנין", "ואפילו", "לזמן", "מרובה"] ∧
     (words.drop 16).take 2 = ["כדקי\"ל", "לאלתר"]) ∧
    ((evidence true d false = true ↔ d = true) ∧ evidence false d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem pouch (i d : Bool) :
    ((context28ap1.drop 0).take 8 = ["או", "שמצאו", "בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר"] ∧
     (words.drop 18).take 5 = ["מצאו", "קשור", "בכיס", "בארנקי", "ובטבעת"]) ∧
    (evidence i d true = true ∧ (evidence true d false ≠ evidence true d true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

end Talmud.DelayAndTheRecognizableContainer
