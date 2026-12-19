import VerifiedTalmud.Catalog
/-! 85a:7. Rabbi Zeira’s argument in support of Ulla needs a lesser offering that stays up even in the specified blood cases. Lesser status alone cannot settle which defect the list means. The answer allows the Paschal offering to appear for wrong intent alone. Model this as a counterexample to transferring the blood precedent to lesser offerings. -/
namespace Talmud.ThePaschalCounterexampleAndItsDefect
open Catalog

def words : List String := ["הרי", "פסח", "דקדשים", "קלים", "הוא", "תרגמא", "בשלא", "לשמן"]

def context85ap4 : List String := ["אמר", "עולא", "אימורי", "קדשים", "קלים", "שהעלן", "לפני", "זריקת", "דמן", "לא", "ירדו", "נעשו", "לחמו", "של", "מזבח"]
def context85ap5 : List String := ["א\"ר", "זירא", "אף", "אנן", "נמי", "תנינא", "שנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים", "ומה", "התם", "דאם", "בא", "לזרוק", "אין", "לו", "לזרוק", "אמרת", "אם", "עלו", "לא", "ירדו", "הכא", "דאם", "בא", "לזרוק", "זורק", "לא", "כל", "שכן"]
def context85ap6 : List String := ["תרגמא", "אקדשי", "קדשים"]
def precedent (lesser bloodDefect : Bool) := lesser && bloodDefect
def mentioned (bloodDefect wrongIntent : Bool) := bloodDefect || wrongIntent
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context85ap4.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rav-zera» then decide ((context85ap5.drop 0).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase (defect : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["הרי", "פסח", "דקדשים", "קלים", "הוא"]) ∧
    (((context85ap5.drop 6).take 6 = ["שנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים"] ∧ (context85ap6.drop 0).take 3 = ["תרגמא", "אקדשי", "קדשים"]) ∧ (precedent true defect ≠ precedent false defect ↔ defect = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases defect <;> decide

theorem consequence (blood intent : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 3 = ["תרגמא", "בשלא", "לשמן"]) ∧
    (((context85ap5.drop 6).take 6 = ["שנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים"] ∧ (context85ap6.drop 0).take 3 = ["תרגמא", "אקדשי", "קדשים"]) ∧ ((mentioned blood intent = true ∧ precedent true blood = false) ↔ blood = false ∧ intent = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases blood <;> cases intent <;> decide

end Talmud.ThePaschalCounterexampleAndItsDefect
