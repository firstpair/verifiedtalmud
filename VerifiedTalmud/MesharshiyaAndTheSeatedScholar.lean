import VerifiedTalmud.Catalog
/-! 16b:10–11. Hold permission to eat and invalidity of service fixed. Whether the comparison survives the objection based on testimony depends precisely on competence to testify in that posture. Model the proposed reply as removing the testimonial impediment only. This change supplies a usable comparison exactly when permission to eat and invalidity of service are both present. -/
namespace Talmud.MesharshiyaAndTheSeatedScholar
open Catalog

def paragraph10 : List String := ["רב", "משרשיא", "אמר", "אתיא", "בקל", "וחומר", "מיושב", "ומה", "יושב", "שאוכל", "אם", "עבד", "חילל", "אונן", "שאינו", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]
def paragraph11 : List String := ["מה", "ליושב", "שכן", "פסול", "לעדות", "מיושב", "תלמיד", "חכם"]

def words : List String := paragraph10 ++ paragraph11
def comparator (mayEat invalid witness : Bool) := mayEat && invalid && witness

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 8).take 5 = ["יושב", "שאוכל", "אם", "עבד", "חילל"] ∧
     (words.drop 21).take 5 = ["מה", "ליושב", "שכן", "פסול", "לעדות"] ∧
     (words.drop 26).take 3 = ["מיושב", "תלמיד", "חכם"]) ∧
    (comparator true true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e i : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 13).take 3 = ["אונן", "שאינו", "אוכל"] ∧
     (words.drop 26).take 3 = ["מיושב", "תלמיד", "חכם"]) ∧
    (comparator e i true ≠ comparator e i false ↔ e = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.MesharshiyaAndTheSeatedScholar
