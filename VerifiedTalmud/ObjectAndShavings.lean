import VerifiedTalmud.Catalog
/-! 42a:15, 42a:16. In Rabbi Yoḥanan’s objection to Reish Lakish, mark prohibitions on the object first and the removed material second. They diverge only for work by a non-Jew for the object itself. Rava’s concern about acquiring the object first explains the restrictive row for an Israelite without identifying this act with accidental breakage. -/
namespace Talmud.ObjectAndShavings
open Catalog

def paragraph15 : List String := ["איתיביה", "עובד", "כוכבים", "ששיפה", "עבודת", "כוכבים", "לצרכו", "היא", "ושיפוייה", "מותרין", "לצרכה", "היא", "אסורה", "ושיפוייה", "מותרין", "וישראל", "ששיפה", "עבודת", "כוכבים", "בין", "לצרכו", "בין", "לצרכה", "היא", "ושיפוייה", "אסורין", "אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"]
def paragraph16 : List String := ["הכא", "נמי", "כדרבא"]
def context41bp2 : List String := ["אתמר", "עבודת", "כוכבים", "שנשתברה", "מאיליה", "רבי", "יוחנן", "אמר", "אסורה", "רשב\"ל", "אמר", "מותרת"]
def context42ap12 : List String := ["ורבא", "אמר", "לעולם", "כי", "פחסה", "ישראל", "נמי", "בטלה", "אלא", "גזרה", "דלמא", "מגבה", "לה", "והדר", "מבטיל", "לה", "והוי", "עבודת", "כוכבים", "ביד", "ישראל", "וכל", "עבודת", "כוכבים", "ביד", "ישראל", "אינה", "בטלה", "לעולם"]
def words : List String := paragraph15 ++ paragraph16

def barred (israel personal : Bool) := (israel || !personal, israel)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context41bp2.drop 5).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context41bp2.drop 9).take 1 = ["רשב\"ל"]) else
  if p = «rava» then decide ((context42ap12.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem filing (israel personal : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 4 = ["לצרכו", "היא", "ושיפוייה", "מותרין"] ∧
     (words.drop 10).take 5 = ["לצרכה", "היא", "אסורה", "ושיפוייה", "מותרין"] ∧
     (words.drop 15).take 4 = ["וישראל", "ששיפה", "עבודת", "כוכבים"] ∧
     (words.drop 26).take 6 = ["אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"]) ∧
    ((barred israel personal).1 ≠ (barred israel personal).2 ↔ israel = false ∧ personal = false) := by
  refine ⟨by decide, ?_⟩
  cases israel <;> cases personal <;> decide

theorem decree (personal : Bool) :
    (inPassage «rava» = true ∧
     (context42ap12.drop 9).take 7 = ["גזרה", "דלמא", "מגבה", "לה", "והדר", "מבטיל", "לה"] ∧
     (words.drop 32).take 3 = ["הכא", "נמי", "כדרבא"]) ∧
    (barred true personal = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases personal <;> decide

end Talmud.ObjectAndShavings
