import VerifiedTalmud.Catalog
/-! 71a:8–9. Encode the Meir–Yehudah pair as the first group. Exchanging groups has the same effect on the assignment of responsibility as applying the proposed correction. Count only payment upon the divorce described here. The reversal changes the outcome in either group exactly in the refusal branch, leaving the option of annulment intact. -/
namespace Talmud.MeirAndTheReversedAttribution
open Catalog

def paragraph8 : List String := ["וסבר", "רבי", "מאיר", "הוא", "נותן", "אצבע", "בין", "שיניה", "והתניא", "האשה", "שנדרה", "בנזיר", "ושמע", "בעלה", "ולא", "הפר", "לה", "רבי", "מאיר", "ורבי", "יהודה", "אומרים", "היא", "נתנה", "אצבע", "בין", "שיניה", "לפיכך", "אם", "רצה", "הבעל", "להפר", "יפר", "ואם", "אמר", "אי", "אפשי", "באשה", "נדרנית", "תצא", "שלא", "בכתובה"]
def paragraph9 : List String := ["רבי", "יוסי", "ורבי", "אלעזר", "אומרים", "הוא", "נותן", "אצבע", "בין", "שיניה", "לפיכך", "אם", "רצה", "הבעל", "להפר", "יפר", "ואם", "אמר", "אי", "אפשי", "באשה", "נדרנית", "יוציא", "ויתן", "כתובה", "איפוך", "ר\"מ", "ורבי", "יהודה", "אומרים", "הוא", "נותן", "רבי", "יוסי", "ורבי", "אלעזר", "אומרים", "היא", "נתנה"]

def words : List String := paragraph8 ++ paragraph9
def husband (firstGroup invert : Bool) := firstGroup == invert
def paid (firstGroup invert refuses : Bool) := refuses && husband firstGroup invert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["ורבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 42).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (g i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 7 = ["רבי", "מאיר", "ורבי", "יהודה", "אומרים", "היא", "נתנה"] ∧
     (words.drop 42).take 7 = ["רבי", "יוסי", "ורבי", "אלעזר", "אומרים", "הוא", "נותן"] ∧
     (words.drop 67).take 1 = ["איפוך"]) ∧
    (husband (!g) i = husband g (!i) ∧ husband g i ≠ husband (!g) i) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

theorem consequence (g r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 3 = ["תצא", "שלא", "בכתובה"] ∧
     (words.drop 64).take 3 = ["יוציא", "ויתן", "כתובה"] ∧
     (words.drop 67).take 7 = ["איפוך", "ר\"מ", "ורבי", "יהודה", "אומרים", "הוא", "נותן"]) ∧
    (paid g false r ≠ paid g true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.MeirAndTheReversedAttribution
