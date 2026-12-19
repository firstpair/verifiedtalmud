import VerifiedTalmud.Catalog
/-! 4b:12. Rav Yehuda reports Shmuel’s morning and evening checks for ritual purity. In an equal twelve-hour illustration, compare the last known examination at one and two complete intervals before discovery. Rav Pappa raises this issue with Rava at 4b:13. Use an offset strictly inside a twelve-hour interval. Three intervals are touched without extending the elapsed-time cap. -/
namespace Talmud.AnAdditionalExaminationInterval
open Catalog

def words : List String := ["וזו", "הואיל", "ולא", "בדקה", "הפסידה", "עונה", "מאי", "עונה", "עונה", "יתירה"]

def context4bp11 : List String := ["כי", "הא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "חכמים", "תקנו", "להן", "לבנות", "ישראל", "שיהו", "בודקות", "עצמן", "שחרית", "וערבית", "שחרית", "להכשיר", "טהרות", "של", "לילה", "וערבית", "להכשיר", "טהרות", "של", "יום"]
def context4bp13 : List String := ["א\"ל", "רב", "פפא", "לרבא", "והא", "זימנין", "משכחת", "לה", "ג'", "עונות", "במעת", "לעת", "השוו", "חכמים", "מדותיהן", "שלא", "תחלוק", "במעת", "לעת"]
def lookback (gap : Nat) := min gap 24
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context4bp11.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context4bp11.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-pappa» then decide ((context4bp13.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((context4bp13.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["וזו", "הואיל", "ולא", "בדקה", "הפסידה", "עונה"] ∧
     (words.drop 6).take 4 = ["מאי", "עונה", "עונה", "יתירה"]) ∧
    (((context4bp11.drop 17).take 10 = ["שחרית", "להכשיר", "טהרות", "של", "לילה", "וערבית", "להכשיר", "טהרות", "של", "יום"]) ∧ (lookback 24 = lookback 12 + 12 ∧ (12 ≤ n → lookback (n+12) = 24))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold lookback
  omega

theorem consequence (start : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 2 = ["עונה", "יתירה"]) ∧
    (((context4bp13.drop 12).take 7 = ["השוו", "חכמים", "מדותיהן", "שלא", "תחלוק", "במעת", "לעת"]) ∧ (0 < start → start < 12 → (start+24)/12 = 2 ∧ lookback (start+24) = 24)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold lookback
  omega

end Talmud.AnAdditionalExaminationInterval
