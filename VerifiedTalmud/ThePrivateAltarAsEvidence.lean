import VerifiedTalmud.Catalog
/-! 68b:9–10, 68b:11–12. Follow the objection after Rav’s reference to Eleazar and Rav Sheisha’s distinction between priesthood and service. With transfer disallowed, private eligibility alone cannot establish the Temple case. Its conclusion about an item already on the altar has independent support in the verse. Under that premise allowing or denying the private-altar analogy is immaterial. -/
namespace Talmud.ThePrivateAltarAsEvidence
open Catalog

def paragraph9 : List String := ["ונילף", "מבמה"]
def paragraph10 : List String := ["מבמה", "לא", "יליף"]
def paragraph11 : List String := ["ולא", "והתניא", "מנין", "ליוצא", "שאם", "עלה", "לא", "ירד", "שהרי", "יוצא", "כשר", "בבמה"]
def paragraph12 : List String := ["תנא", "(ויקרא", "ו,", "ב)", "אזאת", "תורת", "העולה", "סמיך", "ליה"]
def context68bp8 : List String := ["אמר", "רב", "שישא", "בריה", "דרב", "אידי", "מידי", "דהוה", "אמראות", "נגעים", "דלאו", "עבודה", "היא", "ובעיא", "כהונה"]
def context68bp5 : List String := ["ולא", "והא\"ר", "זירא", "שחיטת", "פרה", "בזר", "פסולה", "ומחוי", "רב", "עלה", "אלעזר", "וחוקה"]
def context68bp4 : List String := ["מאי", "שנא", "שמאל", "דאית", "ליה", "הכשירה", "ביוה\"כ", "ולילה", "אית", "ליה", "הכשירה", "באיברים", "ופדרים", "זר", "נמי", "אית", "ליה", "הכשירה", "בשחיטה", "שחיטה", "לאו", "עבודה", "היא"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def acceptedRoute (direct privateCase permitTransfer : Bool) := direct || (privateCase && permitTransfer)

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((context68bp8.drop 1).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  if p = «elazar» then decide ((context68bp5.drop 10).take 1 = ["אלעזר"]) else
  if p = «rav» then decide ((context68bp5.drop 7).take 3 = ["ומחוי", "רב", "עלה"]) else
  false

theorem noSimpleTransfer (d : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «elazar» = true ∧
     inPassage «rav» = true ∧
     (context68bp4.drop 19).take 4 = ["שחיטה", "לאו", "עבודה", "היא"] ∧
     (context68bp8.drop 10).take 5 = ["דלאו", "עבודה", "היא", "ובעיא", "כהונה"] ∧
     (words.drop 0).take 2 = ["ונילף", "מבמה"] ∧
     (words.drop 2).take 3 = ["מבמה", "לא", "יליף"]) ∧
    (acceptedRoute d true false ≠ acceptedRoute d true true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem supportingAnalogy (p a : Bool) :
    ((words.drop 13).take 4 = ["שהרי", "יוצא", "כשר", "בבמה"] ∧
     (words.drop 21).take 5 = ["אזאת", "תורת", "העולה", "סמיך", "ליה"]) ∧
    (acceptedRoute true p a = true ∧ acceptedRoute true p a = acceptedRoute true p (!a)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.ThePrivateAltarAsEvidence
