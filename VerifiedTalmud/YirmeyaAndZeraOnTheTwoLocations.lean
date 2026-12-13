import VerifiedTalmud.Catalog
/-! 19a:16–17. Test the public-domain exemption under two candidate location rules, taking the initial displacement or taking the resulting damage. Only movements between domains distinguish them. The stated contrast between the beginning and the end singles out the transition from public to private. This compares location predicates without extending the answer to other classifications. -/
namespace Talmud.YirmeyaAndZeraOnTheTwoLocations
open Catalog

def paragraph16 : List String := ["בעא", "מיניה", "ר'", "ירמיה", "מר'", "זירא", "היתה", "מהלכת", "ברה\"ר", "(ובעטה)", "והתיזה", "והזיקה", "מהו", "לקרן", "מדמינן", "ליה", "וחייבת", "או", "דלמא", "תולדה", "דרגל", "הוא", "ופטורה", "אמר", "ליה", "מסתברא", "תולדה", "דרגל", "הוא"]
def paragraph17 : List String := ["התיזה", "ברה\"ר", "והזיקה", "ברה\"י", "מהו", "א\"ל", "עקירה", "אין", "כאן", "הנחה", "יש", "כאן"]

def words : List String := paragraph16 ++ paragraph17
def test (useLanding startPrivate endPrivate : Bool) := if useLanding then endPrivate else startPrivate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 3 = ["היתה", "מהלכת", "ברה\"ר"] ∧
     (words.drop 29).take 4 = ["התיזה", "ברה\"ר", "והזיקה", "ברה\"י"] ∧
     (words.drop 35).take 6 = ["עקירה", "אין", "כאן", "הנחה", "יש", "כאן"]) ∧
    (test true a b ≠ test false a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 4 = ["מסתברא", "תולדה", "דרגל", "הוא"] ∧
     (words.drop 35).take 6 = ["עקירה", "אין", "כאן", "הנחה", "יש", "כאן"]) ∧
    ((test true a b = true ∧ test false a b = false) ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YirmeyaAndZeraOnTheTwoLocations
