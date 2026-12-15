import VerifiedTalmud.Catalog
/-! 34a:2–3. Reish Lakish: he is flogged; Rabbi Yoḥanan: he is not. The flag marks eating before the sprinkling. “Any sacred thing he shall not touch” applies equally before and after the sprinkling; Rabbi Yoḥanan learns from Bardela’s tradition that the lashes apply only after it. -/
namespace Talmud.LashesBeforeTheSprinkling
open Catalog

def paragraph2 : List String := ["ואכתי", "מיבעי", "ליה", "לטמא", "שאכל", "בשר", "קודש", "לפני", "זריקה", "דאתמר", "טמא", "שאכל", "בשר", "קודש", "לפני", "זריקה", "ריש", "לקיש", "אמר", "לוקה", "ורבי", "יוחנן", "אמר", "אינו", "לוקה"]
def paragraph3 : List String := ["ריש", "לקיש", "אמר", "לוקה", "בכל", "קודש", "לא", "תגע", "לא", "שנא", "לפני", "זריקה", "ולא", "שנא", "לאחר", "זריקה", "רבי", "יוחנן", "אמר", "אינו", "לוקה", "כדתני", "ברדלא", "אתיא", "טומאתו", "טומאתו", "וכי", "כתב", "ההוא", "לאחר", "זריקה"]

def words : List String := paragraph2 ++ paragraph3
abbrev lashed (p : Person) (beforeSprinkling : Bool) : Bool := if p = «rabbi-shimon-b-lakish» then true else !beforeSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 9 = ["ריש", "לקיש", "אמר", "לוקה", "ורבי", "יוחנן", "אמר", "אינו", "לוקה"]) ∧
    (lashed «rabbi-shimon-b-lakish» b = true ∧ lashed «rabbi-yochanan-b-napacha» true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 8 = ["לא", "שנא", "לפני", "זריקה", "ולא", "שנא", "לאחר", "זריקה"]) ∧
    (lashed «rabbi-shimon-b-lakish» false = true ∧ lashed «rabbi-yochanan-b-napacha» false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LashesBeforeTheSprinkling
