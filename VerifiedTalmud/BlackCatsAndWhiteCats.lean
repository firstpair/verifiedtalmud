import VerifiedTalmud.Catalog
/-! 80b:6–7. The flags mark that the animal cleans the house of vermin and that it is black. The baraita permits a white cat; Rav’s prohibition is of a black one. The flags mark that the cat was black and that its parent was white. Rav’s cat was a black one born of a white one. -/
namespace Talmud.BlackCatsAndWhiteCats
open Catalog

def paragraph6 : List String := ["מיתיבי", "רבי", "שמעון", "בן", "אלעזר", "אומר", "מגדלין", "כלבים", "כופרין", "וחתולין", "וקופין", "וחולדות", "סנאים", "מפני", "שעשויין", "לנקר", "את", "הבית", "לא", "קשיא", "הא", "באוכמא", "הא", "בחיורא"]
def paragraph7 : List String := ["והא", "מעשה", "דרב", "אוכמא", "הוה", "התם", "אוכמא", "בר", "חיורא", "הוה", "והא", "מבעיא", "בעיא", "ליה", "רבינא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayRaiseCat (cleansHouse black : Bool) : Bool := cleansHouse && !black
abbrev dangerousCat (black parentWhite : Bool) : Bool := black && parentWhite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 26).take 1 = ["דרב"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["מגדלין", "כלבים", "כופרין", "וחתולין"]) ∧
    (mayRaiseCat c b = true ↔ c = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (b w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 4 = ["אוכמא", "בר", "חיורא", "הוה"]) ∧
    (dangerousCat b w = true ↔ b = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.BlackCatsAndWhiteCats
