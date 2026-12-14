import VerifiedTalmud.Catalog
/-! 57b:7–8. A true flag means the dedication follows the building, as Shmuel rules. Count the ox, the donkey, the sheep and the garment. -/
namespace Talmud.BuildingStonesAndParticulars
open Catalog

def paragraph7 : List String := ["רב", "פפא", "אמר", "הכא", "באבני", "בנין", "המסורות", "לגזבר", "עסקינן", "כדשמואל", "דאמר", "שמואל", "בונין", "בחול", "ואח\"כ", "מקדישין:"]
def paragraph8 : List String := ["אין", "בהן", "תשלומי", "כפל", "(וכו'):", "מנהני", "מילי", "דת\"ר", "(שמות", "כב,", "ח)", "על", "כל", "דבר", "פשע", "כלל", "על", "שור", "על", "חמור", "על", "שה", "על", "שלמה", "פרט", "על", "כל", "אבדה", "אשר", "יאמר", "חזר", "וכלל"]

def words : List String := paragraph7 ++ paragraph8
abbrev sacredDuringWork (dedicatedAfter : Bool) := !dedicatedAfter

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["דאמר", "שמואל", "בונין", "בחול"]) ∧
    (sacredDuringWork d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o d s g : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 9 = ["על", "שור", "על", "חמור", "על", "שה", "על", "שלמה", "פרט"]) ∧
    (o = 1 → d = 1 → s = 1 → g = 1 → o + d + s + g = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BuildingStonesAndParticulars
