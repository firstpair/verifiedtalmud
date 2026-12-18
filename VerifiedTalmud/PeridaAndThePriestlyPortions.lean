import VerifiedTalmud.Catalog
/-! 28a:1–2. The first person continues Perida’s answer at the end of 27b. Yitzhak transmits Yohanan’s prohibition. Track only the condition on setting aside the priestly gifts, without inferring that Perida always ate when permitted. Yitzhak compares eating before separation to eating untithed produce. The Gemara declines to adopt the prohibition. This addresses eating alone and leaves the obligation to give the gifts intact. -/
namespace Talmud.PeridaAndThePriestlyPortions
open Catalog

def paragraph1 : List String := ["ולא", "ברכתי", "לפני", "כהן", "ולא", "אכלתי", "מבהמה", "שלא", "הורמו", "מתנותיה"]
def paragraph2 : List String := ["דא\"ר", "יצחק", "א\"ר", "יוחנן", "אסור", "לאכול", "מבהמה", "שלא", "הורמו", "מתנותיה", "ואמר", "ר'", "יצחק", "כל", "האוכל", "מבהמה", "שלא", "הורמו", "מתנותיה", "כאילו", "אוכל", "טבלים", "ולית", "הלכתא", "כוותיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev eat1470 (strict separated : Bool) := !strict || separated
abbrev practice1470 (separated : Bool) := separated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-perida» then decide ((words.drop 4).take 2 = ["ולא", "אכלתי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 2 = ["דא\"ר", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["ולא", "אכלתי", "מבהמה", "שלא", "הורמו", "מתנותיה"] ∧
     (words.drop 14).take 6 = ["אסור", "לאכול", "מבהמה", "שלא", "הורמו", "מתנותיה"]) ∧
    (practice1470 s = eat1470 true s ∧ (practice1470 s = true → eat1470 false s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 6 = ["כאילו", "אוכל", "טבלים", "ולית", "הלכתא", "כוותיה"]) ∧
    (eat1470 false s ≠ practice1470 s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PeridaAndThePriestlyPortions
