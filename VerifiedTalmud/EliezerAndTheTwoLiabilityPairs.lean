import VerifiedTalmud.Catalog
/-! 6b:2–8. Record misuse first and the listed further liabilities second. Moving to the later case reverses the first verdict for each teacher but preserves the second. The four joint verdicts distinguish all four teacher and case combinations. The second component identifies the teacher and agreement of the two components identifies the later case. -/
namespace Talmud.EliezerAndTheTwoLiabilityPairs
open Catalog

def paragraph2 : List String := ["ר'", "אליעזר", "אומר", "מועלין", "בו", "ואין", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא"]
def paragraph3 : List String := ["ר\"ע", "אומר", "אין", "מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא"]
def paragraph4 : List String := ["אמר", "ר\"ע", "והרי", "המפריש", "חטאתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ואחר", "כך", "נמצאת", "הראשונה", "והרי", "שתיהן", "עומדות"]
def paragraph5 : List String := ["לא", "כשם", "שדמה", "פוטר", "את", "בשרה", "כך", "הוא", "פוטר", "את", "בשר", "חברתה"]
def paragraph6 : List String := ["אם", "פטר", "דמה", "את", "בשר", "חברתה", "מן", "המעילה", "דין", "הוא", "שיפטר", "את", "בשר", "עצמה"]
def paragraph7 : List String := ["אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים"]
def paragraph8 : List String := ["רבי", "אליעזר", "אומר", "אין", "מועלין", "בהן", "ואין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "רבי", "עקיבא", "אומר", "מועלין", "בהן", "וחייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def verdict (akiva later : Bool) := (akiva == later, akiva)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 72).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 85).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 5 = ["מועלין", "בו", "ואין", "חייבין", "עליו"] ∧
     (words.drop 14).take 5 = ["אין", "מועלין", "בו", "וחייבין", "עליו"] ∧
     (words.drop 75).take 6 = ["אין", "מועלין", "בהן", "ואין", "חייבין", "עליהן"] ∧
     (words.drop 88).take 4 = ["מועלין", "בהן", "וחייבין", "עליהן"]) ∧
    ((verdict a true).1 ≠ (verdict a false).1 ∧ (verdict a true).2 = (verdict a false).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b x y : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 65).take 7 = ["אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים"] ∧
     (words.drop 85).take 7 = ["רבי", "עקיבא", "אומר", "מועלין", "בהן", "וחייבין", "עליהן"] ∧
     (words.drop 72).take 6 = ["רבי", "אליעזר", "אומר", "אין", "מועלין", "בהן"]) ∧
    (verdict a x = verdict b y ↔ a = b ∧ x = y) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases x <;> cases y <;> decide

end Talmud.EliezerAndTheTwoLiabilityPairs
