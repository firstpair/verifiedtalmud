import VerifiedTalmud.Catalog
/-! 10b:26–27. A true flag marks the night on which the Egyptians were drowning. A true flag stands for God and a false flag for others who are made to rejoice. -/
namespace Talmud.NoSongWhileDrowning
open Catalog

def paragraph26 : List String := ["ואמר", "רבי", "יוחנן", "מאי", "דכתיב", "(שמות", "יד,", "כ)", "ולא", "קרב", "זה", "אל", "זה", "כל", "הלילה", "בקשו", "מלאכי", "השרת", "לומר", "שירה", "אמר", "הקב\"ה", "מעשה", "ידי", "טובעין", "בים", "ואתם", "אומרים", "שירה"]
def paragraph27 : List String := ["אמר", "רבי", "אלעזר", "הוא", "אינו", "שש", "אבל", "אחרים", "משיש", "ודיקא", "נמי", "דכתיב", "כן", "ישיש", "ולא", "כתיב", "ישוש", "ש\"מ"]

def words : List String := paragraph26 ++ paragraph27
abbrev songAllowed (drowning : Bool) := !drowning
abbrev rejoices (self : Bool) := !self

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 31).take 1 = ["אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 7 = ["מעשה", "ידי", "טובעין", "בים", "ואתם", "אומרים", "שירה"]) ∧
    (songAllowed d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 6 = ["הוא", "אינו", "שש", "אבל", "אחרים", "משיש"]) ∧
    (rejoices a ≠ rejoices b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoSongWhileDrowning
