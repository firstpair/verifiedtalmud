import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36a:2–3. Assume the cited lenient view of mere publicity. The flag indicates a vow based on the public’s consent. Restrict this result to optional ends. Treat the reinstatement of the uniquely precise teacher as the passage’s illustration of a mitzva purpose. Leave Ravina unnumbered. -/
namespace Talmud.TheVowAndTheTeachersReturn
open Catalog

def paragraph2 : List String := ["דמדרינן", "ליה", "על", "דעת", "רבים", "דאמר", "אמימר", "הלכתא", "אפילו", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "רבים", "אין", "לו", "הפרה"]
def paragraph3 : List String := ["והני", "מילי", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה", "כי", "ההוא", "מקרי", "דרדקי", "דאדריה", "רב", "אחא", "על", "דעת", "רבים", "דהוה", "פשע", "בינוקי", "ואהדריה", "רבינא", "דלא", "אישתכח", "דדייק", "כוותיה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayDissolve (publicConsent mitzva : Bool) := !publicConsent || mitzva

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 6).take 1 = ["אמימר"]) else
  if p = «rav-aha» then decide ((words.drop 38).take 2 = ["רב", "אחא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph3.drop 24).take 1 = ["רבינא"]) else
  false

theorem textualCase (p : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «amemar» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 5).take 3 = ["דאמר", "אמימר", "הלכתא"] ∧
     (words.drop 11).take 12 = ["נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "רבים", "אין", "לו", "הפרה"]) ∧
    (mayDissolve p false = false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «amemar» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 27).take 6 = ["אבל", "לדבר", "מצוה", "יש", "לו", "הפרה"] ∧
     (words.drop 37).take 6 = ["דאדריה", "רב", "אחא", "על", "דעת", "רבים"] ∧
     (words.drop 46).take 6 = ["ואהדריה", "רבינא", "דלא", "אישתכח", "דדייק", "כוותיה:"]) ∧
    (mayDissolve p true ≠ mayDissolve p false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheVowAndTheTeachersReturn
