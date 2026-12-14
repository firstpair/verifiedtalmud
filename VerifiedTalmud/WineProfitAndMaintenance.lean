import VerifiedTalmud.Catalog
/-! 54b:1–3. Let w be the later value of the wine. Rav Yosef assigns the increase to the orphans. A true flag marks Rabbi Yoḥanan’s advice that designating land limits her maintenance. Reish Lakish reads it as an increase. -/
namespace Talmud.WineProfitAndMaintenance
open Catalog

def paragraph1 : List String := ["ארבע", "מאה", "זוזי", "מן", "חמרא", "לברת", "אייקר", "חמרא", "אמר", "רב", "יוסף", "רווחא", "ליתמי"]
def paragraph2 : List String := ["קריביה", "דרבי", "יוחנן", "הוה", "להו", "איתת", "אבא", "דהוה", "קמפסדה", "מזוני", "אתו", "לקמיה", "דרבי", "יוחנן", "אמר", "להו", "איזילו", "ואמרו", "ליה", "לאבוכון", "דנייחד", "לה", "ארעא", "למזונה"]
def paragraph3 : List String := ["אתו", "לקמיה", "דריש", "לקיש", "אמר", "להו", "כל", "שכן", "שריבה", "לה", "מזונות", "אמרו", "ליה", "והא", "רבי", "יוחנן", "לא", "אמר", "הכי", "אמר", "להו", "זילו", "הבו", "לה", "ואי", "לא", "מפיקנא", "לכו", "רבי", "יוחנן", "מאונייכו", "אתו", "לקמיה", "דרבי", "יוחנן", "אמר", "להו", "מה", "אעשה", "שכנגדי", "חלוק", "עלי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev limited (yohananView : Bool) := yohananView

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 1 = ["יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 40).take 1 = ["לקיש"]) else
  false

theorem textualCase (v w g : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["ארבע", "מאה", "זוזי", "מן", "חמרא", "לברת"]) ∧
    (v = 400 → w = v + g → w - v = g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 74).take 5 = ["מה", "אעשה", "שכנגדי", "חלוק", "עלי"]) ∧
    (limited a ≠ limited b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WineProfitAndMaintenance
