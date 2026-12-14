import VerifiedTalmud.Catalog
/-! 75a:8–9. A true flag means the months of gestation were completed. The dispute is stated for a premature birth. For Rabbi Yoḥanan the air of the world decides, so birth alone suffices. For Reish Lakish the months decide. -/
namespace Talmud.PrematureFetusFat
open Catalog

def paragraph8 : List String := ["הטילה", "נפל", "רבי", "יוחנן", "אמר", "חלבו", "כחלב", "בהמה", "ורבי", "שמעון", "בן", "לקיש", "אמר", "חלבו", "כחלב", "חיה"]
def paragraph9 : List String := ["רבי", "יוחנן", "אמר", "חלבו", "כחלב", "בהמה", "אוירא", "גרים", "רבי", "שמעון", "בן", "לקיש", "אמר", "חלבו", "כחלב", "חיה", "חדשים", "גרמי"]

def words : List String := paragraph8 ++ paragraph9
abbrev yohananDomestic (_months : Bool) := true
abbrev lakishDomestic (months : Bool) := months

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 1 = ["לקיש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 14 = ["רבי", "יוחנן", "אמר", "חלבו", "כחלב", "בהמה", "ורבי", "שמעון", "בן", "לקיש", "אמר", "חלבו", "כחלב", "חיה"]) ∧
    (yohananDomestic m ≠ lakishDomestic m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 2 = ["אוירא", "גרים"] ∧
     (words.drop 32).take 2 = ["חדשים", "גרמי"]) ∧
    (lakishDomestic a = lakishDomestic b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PrematureFetusFat
