import VerifiedTalmud.Catalog
/-! 30a:10–11. Treat continuity as the sole disputed condition. A case lacking it distinguishes the reports. The model assumes the other requirements and considers the reported status only. Observations on two cases distinguish the two positions unless both already meet the stricter condition. -/
namespace Talmud.ShmuelAndTheDisjointPlaces
open Catalog

def paragraph10 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "השוחט", "בשנים", "ושלשה", "מקומות", "שחיטתו", "כשרה", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "בעינן", "שחיטה", "מפורעת", "וליכא"]
def paragraph11 : List String := ["ואף", "ר\"ש", "בן", "לקיש", "סבר", "בעינן", "שחיטה", "מפורעת", "דא\"ר", "שמעון", "בן", "לקיש", "מנין", "לשחיטה", "שהיא", "מפורעת", "שנאמר", "(ירמיהו", "ט,", "ז)", "חץ", "שחוט", "לשונם", "מרמה", "דבר"]

def words : List String := paragraph10 ++ paragraph11
def passes (needsContinuity continuous : Bool) := !needsContinuity || continuous

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["דשמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "השוחט"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 30).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 3 = ["בשנים", "ושלשה", "מקומות"] ∧
     (words.drop 17).take 4 = ["בעינן", "שחיטה", "מפורעת", "וליכא"]) ∧
    (passes true c ≠ passes false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 5 = ["ואף", "ר\"ש", "בן", "לקיש", "סבר"] ∧
     (words.drop 17).take 3 = ["בעינן", "שחיטה", "מפורעת"]) ∧
    ((passes true a, passes true b) = (passes false a, passes false b) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShmuelAndTheDisjointPlaces
