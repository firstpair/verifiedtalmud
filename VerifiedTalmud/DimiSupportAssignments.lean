import VerifiedTalmud.Catalog
/-! 10a:5–6. Record the two pairings as the report gives them. Rav Yirmeya’s argument from the lighter case concludes that the offering is invalid, which is Rabbi Yoḥanan’s side. Rav Dimi and the two principals support no one in this record. -/
namespace Talmud.DimiSupportAssignments
open Catalog

def paragraph5 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "מתיב", "רב", "ירמיה", "לסיועיה", "לרבי", "יוחנן", "ורבי", "אילא", "לסיועיה", "לריש", "לקיש"]
def paragraph6 : List String := ["רב", "ירמיה", "לסיועיה", "לרבי", "יוחנן", "ומה", "במקום", "שאם", "אמר", "הריני", "שוחט", "חוץ", "לזמנו", "שהוא", "כשר", "שחטו", "על", "מנת", "לזרוק", "דמו", "חוץ", "לזמנו", "פסול", "מקום", "שאם", "אמר", "הריני", "שוחט", "שלא", "לשמו", "פסול", "שחטו", "על", "מנת", "לזרוק", "דמו", "שלא", "לשמו", "אינו", "דין", "שיהא", "פסול"]

def words : List String := paragraph5 ++ paragraph6
abbrev supports (p : Person) : Option Person := if p = «rabbi-yirmeyah» then some «rabbi-yochanan-b-napacha» else if p = «rabbi-ila-jerusalem» then some «rabbi-shimon-b-lakish» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 1 = ["ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 12).take 1 = ["אילא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 5 = ["ורבי", "אילא", "לסיועיה", "לריש", "לקיש"]) ∧
    (supports «rabbi-yirmeyah» = some «rabbi-yochanan-b-napacha» ∧ supports «rabbi-ila-jerusalem» = some «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 4 = ["אינו", "דין", "שיהא", "פסול"]) ∧
    (supports «rabbi-yirmeyah» ≠ supports «rabbi-ila-jerusalem» ∧ supports «rav-dimi» = none ∧ supports «rabbi-yochanan-b-napacha» = none ∧ supports «rabbi-shimon-b-lakish» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DimiSupportAssignments
