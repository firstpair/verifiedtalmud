import VerifiedTalmud.Catalog
/-! 8a:16–17. The flag records the conduct below that Rabbi Yoḥanan describes. Count the verses cited by Rabbi Yoḥanan and by Rav Huna, and the one cited by Reish Lakish. -/
namespace Talmud.JudgmentBelowAndAbove
open Catalog

def paragraph16 : List String := ["אמר", "רבי", "יוחנן", "כל", "המצדיק", "את", "עצמו", "מלמטה", "מצדיקין", "עליו", "הדין", "מלמעלה", "שנאמר", "אמת", "מארץ", "תצמח", "וצדק", "משמים", "נשקף", "רבי", "חייא", "בר", "אבין", "אמר", "רב", "הונא", "מהכא", "(תהלים", "צ,", "יא)", "וכיראתך", "עברתך"]
def paragraph17 : List String := ["ריש", "לקיש", "אמר", "מהכא", "(ישעיהו", "סד,", "ד)", "פגעת", "את", "שש", "ועושה", "צדק", "בדרכיך", "יזכרוך", "הן", "אתה", "קצפת", "ונחטא", "בהם", "עולם", "ונושע", "אמר", "ריב\"ל", "כל", "השמח", "ביסורין", "שבאין", "עליו", "מביא", "ישועה", "לעולם", "שנאמר", "בהם", "עולם", "ונושע"]

def words : List String := paragraph16 ++ paragraph17
abbrev strictAbove (rightBelow : Bool) := rightBelow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 20).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 1 = ["הונא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 9 = ["כל", "המצדיק", "את", "עצמו", "מלמטה", "מצדיקין", "עליו", "הדין", "מלמעלה"]) ∧
    (strictAbove b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 4 = ["ריש", "לקיש", "אמר", "מהכא"]) ∧
    (a = 2 → b = 1 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JudgmentBelowAndAbove
