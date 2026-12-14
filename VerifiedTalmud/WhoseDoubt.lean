import VerifiedTalmud.Catalog
/-! 15b:11–12. A true flag marks a rabbinic obligation. The first case is the rabbinic tithe of carobs. The first wording doubts whether Reish Lakish gave the answer. The corrected wording doubts whether Rabbi Yoḥanan accepted it. Rabbi Abba the priest, who voices the doubt, has no catalog entry. -/
namespace Talmud.WhoseDoubt
open Catalog

def paragraph11 : List String := ["ולימא", "ליה", "כי", "אמינא", "לך", "אנא", "מעשר", "חרובין", "דרבנן", "ואת", "אמרת", "לי", "שביעית", "דאורייתא"]
def paragraph12 : List String := ["אלא", "אמר", "רבי", "אבא", "הכהן", "תמיהני", "אם", "השיבה", "ריש", "לקיש", "לתשובה", "זו", "אם", "השיבה", "הא", "אותבה", "אלא", "אימא", "אם", "קיבלה", "רבי", "יוחנן", "אם", "לא", "קיבלה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev comparable (firstRabbinic secondRabbinic : Bool) := firstRabbinic == secondRabbinic
abbrev doubtAbout (corrected : Bool) : Person := if corrected then «rabbi-yochanan-b-napacha» else «rabbi-shimon-b-lakish»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["מעשר", "חרובין", "דרבנן", "ואת", "אמרת", "לי", "שביעית", "דאורייתא"]) ∧
    (comparable true b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 7 = ["אם", "קיבלה", "רבי", "יוחנן", "אם", "לא", "קיבלה:"]) ∧
    (doubtAbout true = «rabbi-yochanan-b-napacha» ∧ doubtAbout false = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseDoubt
