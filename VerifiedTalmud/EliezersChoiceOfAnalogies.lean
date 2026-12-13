import VerifiedTalmud.Catalog
/-! 79a:4. Rabbi Eliezer’s two conditional proposals pick out exactly one comparison when there is at least one resemblance but no overlap. With no preference rule, equally applicable and equally inapplicable analogies both fail to select a unique guide. -/
namespace Talmud.EliezersChoiceOfAnalogies
open Catalog

def words : List String := ["אמר", "לו", "רבי", "אליעזר", "אני", "דמיתיהו", "לחוץ", "לזמנו", "ואתה", "דמיתו", "לבעל", "מום", "נראה", "למי", "דומה", "אם", "דומה", "לחוץ", "לזמנו", "נדוננו", "מחוץ", "לזמנו", "אם", "דומה", "לבעל", "מום", "נדוננו", "מבעל", "מום"]

def settles (time blemish : Bool) := time != blemish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (t b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 14 = ["אם", "דומה", "לחוץ", "לזמנו", "נדוננו", "מחוץ", "לזמנו", "אם", "דומה", "לבעל", "מום", "נדוננו", "מבעל", "מום"]) ∧
    (settles t b = true ↔ (t = true ∨ b = true) ∧ ¬(t = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 8 = ["אני", "דמיתיהו", "לחוץ", "לזמנו", "ואתה", "דמיתו", "לבעל", "מום"]) ∧
    (settles t b = false ↔ t = b) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.EliezersChoiceOfAnalogies
