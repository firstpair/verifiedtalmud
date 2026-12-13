import VerifiedTalmud.Catalog
/-! 16b:2–5. Test the objection by taking each permission to be confined to its stated setting, courtyard eruv or sukkah. Every setting then has exactly one permissive reading. Under the two restricted readings, permission in the first setting and permission in the second jointly identify opposite settings. This is a countermodel to identifying the views. -/
namespace Talmud.YohananAndTheTwoHangingPartitions
open Catalog

def paragraph2 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ר'", "יהודה", "בשיטת", "רבי", "יוסי", "אמרה", "דאמר", "מחיצה", "תלויה", "מתרת"]
def paragraph3 : List String := ["ולא", "היא", "לא", "ר'", "יהודה", "סבר", "לה", "כר'", "יוסי", "ולא", "ר'", "יוסי", "סבר", "לה", "כר'", "יהודה"]
def paragraph4 : List String := ["לא", "ר'", "יהודה", "סבר", "לה", "כר'", "יוסי", "עד", "כאן", "לא", "קאמר", "ר'", "יהודה", "התם", "אלא", "בעירובי", "חצירות", "דרבנן", "אבל", "הכא", "סוכה", "דאורייתא", "לא"]
def paragraph5 : List String := ["ולא", "רבי", "יוסי", "סבר", "לה", "כר'", "יהודה", "עד", "כאן", "לא", "קאמר", "ר'", "יוסי", "הכא", "אלא", "בסוכה", "דמצות", "עשה", "אבל", "שבת", "דאיסור", "סקילה", "לא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def allow (eruvView sukka : Bool) := if eruvView then !sukka else sukka

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 3 = ["מחיצה", "תלויה", "מתרת"] ∧
     (words.drop 48).take 4 = ["אלא", "בעירובי", "חצירות", "דרבנן"] ∧
     (words.drop 71).take 4 = ["אלא", "בסוכה", "דמצות", "עשה"]) ∧
    (allow true s ≠ allow false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 52).take 5 = ["אבל", "הכא", "סוכה", "דאורייתא", "לא"] ∧
     (words.drop 75).take 5 = ["אבל", "שבת", "דאיסור", "סקילה", "לא"]) ∧
    ((allow true x = true ∧ allow false y = true) ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.YohananAndTheTwoHangingPartitions
