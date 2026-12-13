import VerifiedTalmud.Catalog
/-! 126a:4–5. In the stated threshold case mark a handbreadth opening and the inward position separately. Compare only Rabbi Meir and Rabbi Yose. Both relevant observations must be negative. Either ruling alone leaves the other observation open. -/
namespace Talmud.MeirYoseThresholdContrast
open Catalog

def paragraph4 : List String := ["דתנן", "הכלב", "שאכל", "בשר", "מת", "ומת", "הכלב", "ומוטל", "על", "האסקופה", "ר\"מ", "אומר", "אם", "יש", "בצוארו", "פותח", "טפח", "מביא", "את", "הטומאה", "ואם", "לאו", "אינו", "מביא", "את", "הטומאה"]
def paragraph5 : List String := ["ר'", "יוסי", "אומר", "רואין", "מכנגד", "השקוף", "ולפנים", "הבית", "טמא", "מכנגד", "השקוף", "ולחוץ", "הבית", "טהור"]

def words : List String := paragraph4 ++ paragraph5
def transmits (p : Person) (opening inside : Bool) := if p = «rabbi-meir» then opening else inside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 1 = ["יוסי"]) else
  false

theorem textualCase (o i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 5 = ["אם", "יש", "בצוארו", "פותח", "טפח"] ∧
     (words.drop 30).take 5 = ["מכנגד", "השקוף", "ולפנים", "הבית", "טמא"]) ∧
    (transmits «rabbi-meir» o i ≠ transmits «rabbi-yose-b-chalafta» o i ↔ o ≠ i) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  simp [transmits,h]

theorem consequence (o i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 6 = ["ואם", "לאו", "אינו", "מביא", "את", "הטומאה"] ∧
     (words.drop 37).take 3 = ["ולחוץ", "הבית", "טהור"]) ∧
    ((transmits «rabbi-meir» o i = false ∧ transmits «rabbi-yose-b-chalafta» o i = false) ↔ o = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  simp [transmits,h]

end Talmud.MeirYoseThresholdContrast
