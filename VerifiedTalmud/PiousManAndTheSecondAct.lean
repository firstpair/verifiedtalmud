import VerifiedTalmud.Catalog
/-! 16b:6–7. A pious man should not have intercourse a second time without an examination in between. The flags mark Rava’s view and a pious man. He may repeat it; the baraita requiring examination concerns a woman who handles pure items, not her husband. -/
namespace Talmud.PiousManAndTheSecondAct
open Catalog

def paragraph6 : List String := ["אמר", "ר'", "זירא", "מדברי", "כולם", "נלמד", "בעל", "נפש", "לא", "יבעול", "וישנה"]
def paragraph7 : List String := ["רבא", "אמר", "בועל", "ושונה", "כי", "תניא", "ההיא", "לטהרות"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayRepeat (ravaView pious : Bool) : Bool := ravaView || !pious

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["זירא", "מדברי"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["בעל", "נפש", "לא", "יבעול", "וישנה"]) ∧
    (mayRepeat false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["בועל", "ושונה", "כי", "תניא", "ההיא", "לטהרות"]) ∧
    (mayRepeat true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PiousManAndTheSecondAct
