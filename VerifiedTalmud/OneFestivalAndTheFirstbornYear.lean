import VerifiedTalmud.Catalog
/-! 5b:12–14. For Rabbi Meir once one Festival passes; for the Rabbis three Festivals are needed. The first flag marks a firstborn, the second a year that has passed. Like tithe, the firstborn is not disqualified from one year to the next. -/
namespace Talmud.OneFestivalAndTheFirstbornYear
open Catalog

def paragraph12 : List String := ["ולרבי", "מאיר", "דאמר", "כיון", "שעבר", "עליו", "רגל", "א'", "עובר", "בבל", "תאחר", "מאי", "איכא", "למימר", "אמר", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שהומם", "בתוך", "הרגל", "וחיללו", "ועבר", "עליו", "הרגל", "סלקא", "דעתך", "אמינא", "הואיל", "ומכח", "קמא", "קאתי", "כמאן", "דעבר", "עליה", "כוליה", "רגל", "דמי", "קמ\"ל"]
def paragraph13 : List String := ["והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא", "והא", "מהכא", "נפקא", "מדאחרים", "נפקא", "דתניא", "אחרים", "אומרים", "יכול", "יהא", "בכור", "שעברה", "שנתו", "כפסולי", "המוקדשין", "ויפסל"]
def paragraph14 : List String := ["תלמוד", "לומר", "(דברים", "יד,", "כג)", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "תירושך", "ויצהרך", "ובכורות", "בקרך", "וצאנך", "מקיש", "בכור", "למעשר", "מה", "מעשר", "אינו", "נפסל", "משנה", "לחברתה", "אף", "בכור", "אינו", "נפסל", "משנה", "לחברתה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev delays (meirView : Bool) (festivals : Nat) : Bool := if meirView then festivals ≥ 1 else festivals ≥ 3
abbrev disqualified (firstborn yearPassed : Bool) : Bool := yearPassed && !firstborn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ולרבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 8 = ["כיון", "שעבר", "עליו", "רגל", "א'", "עובר", "בבל", "תאחר"]) ∧
    (delays true 1 = true ∧ delays false 1 = false ∧ delays false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 88).take 6 = ["אף", "בכור", "אינו", "נפסל", "משנה", "לחברתה"]) ∧
    (disqualified true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OneFestivalAndTheFirstbornYear
