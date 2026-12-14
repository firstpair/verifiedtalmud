import VerifiedTalmud.Catalog
/-! 42a:14–15. If the High Priest becomes unfit the deputy serves in his place; the second flag marks the deputy. Even if they kept only the morning and evening Shema they are not delivered to the enemy; the flags mark the two recitations. -/
namespace Talmud.DeputyHighPriestAndTheShema
open Catalog

def paragraph14 : List String := ["כהן", "גדול", "נמי", "האיכא", "מלך", "על", "גביו", "בעבודתו", "קאמר", "ואימא", "סגן", "סגן", "לאו", "ממונה", "הוא", "דתניא", "אמר", "רבי", "חנינא", "סגן", "הכהנים", "למה", "סגן", "ממונה", "שאם", "אירע", "בו", "פסול", "בכהן", "גדול", "נכנס", "ומשמש", "תחתיו"]
def paragraph15 : List String := ["ואמר", "אליהם", "שמע", "ישראל", "מאי", "שנא", "שמע", "ישראל", "אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "אמר", "להן", "הקדוש", "ברוך", "הוא", "לישראל", "אפילו", "לא", "קיימתם", "אלא", "קריאת", "שמע", "שחרית", "וערבית", "אי", "אתם", "נמסרין", "בידם"]

def words : List String := paragraph14 ++ paragraph15
abbrev replaces (highPriestUnfit isDeputy : Bool) := highPriestUnfit && isDeputy
abbrev delivered (morning evening : Bool) := !(morning && evening)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 18).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 46).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 9 = ["שאם", "אירע", "בו", "פסול", "בכהן", "גדול", "נכנס", "ומשמש", "תחתיו"]) ∧
    (replaces true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 8 = ["קריאת", "שמע", "שחרית", "וערבית", "אי", "אתם", "נמסרין", "בידם"]) ∧
    (delivered true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DeputyHighPriestAndTheShema
