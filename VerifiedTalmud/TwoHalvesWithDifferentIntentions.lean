import VerifiedTalmud.Catalog
/-! 12b:18. Hold one outside-place intent and one outside-time intent for normally eaten portions. In half-olive units swapping the order and the corresponding quantities leaves both their total test and the quantity assigned to time unchanged. No independent punitive inference is made. Together the halves reach a full measure, yet in either order only half belongs to time. Contrast the inference on the next side for two time halves. Require the other permitting conditions there. -/
namespace Talmud.TwoHalvesWithDifferentIntentions
open Catalog

def words : List String := ["ומאי", "קמ\"ל", "הא", "בהדיא", "קתני", "לה", "לאכול", "כזית", "בחוץ", "וכזית", "למחר", "כזית", "למחר", "וכזית", "בחוץ", "כחצי", "זית", "בחוץ", "וכחצי", "זית", "למחר", "כחצי", "זית", "למחר", "וכחצי", "זית", "בחוץ", "פסול", "ואין", "בו", "כרת"]
def context12bp17 : List String := ["אביי", "אמר", "אפי'", "תימא", "רבנן", "לא", "תימא", "הא", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "אלא", "אימא", "הא", "לאכול", "ולאכול", "דבר", "שדרכו", "לאכול"]
def context13ap1 : List String := ["הא", "תו", "למה", "לי", "אי", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "קמ\"ל", "דמצטרף", "מרישא", "(דסיפא)", "שמעת", "מינה", "(דקתני", "כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "פסול", "הא", "כחצי", "זית", "למחר", "וכחצי", "זית", "למחר", "פיגול)"]


def mixed (timeFirst : Bool) (a b : Nat) :=
  (2 ≤ a + b, if timeFirst then a else b)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context12bp17.drop 0).take 2 = ["אביי", "אמר"]) else
  false

theorem order (a b : Nat) :
    (inPassage «abaye» = true ∧
     (context12bp17.drop 19).take 3 = ["דבר", "שדרכו", "לאכול"] ∧
     (words.drop 6).take 9 = ["לאכול", "כזית", "בחוץ", "וכזית", "למחר", "כזית", "למחר", "וכזית", "בחוץ"] ∧
     (words.drop 27).take 4 = ["פסול", "ואין", "בו", "כרת"]) ∧
    (mixed true a b = mixed false b a) := by
  refine ⟨by decide, ?_⟩
  simp [mixed, Nat.add_comm]

theorem halves :
    (inPassage «abaye» = true ∧
     (context13ap1.drop 26).take 7 = ["כחצי", "זית", "למחר", "וכחצי", "זית", "למחר", "פיגול)"] ∧
     (words.drop 15).take 12 = ["כחצי", "זית", "בחוץ", "וכחצי", "זית", "למחר", "כחצי", "זית", "למחר", "וכחצי", "זית", "בחוץ"]) ∧
    ((mixed true 1 1).1 ∧ (mixed false 1 1).1 ∧ (mixed true 1 1).2 < 2 ∧ (mixed false 1 1).2 < 2 ∧ 2 ≤ (mixed true 2 0).2) := by
  refine ⟨by decide, ?_⟩
  simp [mixed]

end Talmud.TwoHalvesWithDifferentIntentions
