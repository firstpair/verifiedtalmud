import VerifiedTalmud.Catalog
/-! 96b:7–8. The first flag marks that it was found after the replacement was slaughtered, the second after midday, the third Rabbi Zeira’s view. Rabba reads the mishna as before or after the slaughter. The flags are as above. For Rabbi Zeira it is before or after midday, the time of slaughter. -/
namespace Talmud.BeforeOrAfterMidday
open Catalog

def paragraph7 : List String := ["איתמר", "רבה", "אמר", "קודם", "שחיטה", "ולאחר", "שחיטה", "שנינו", "רבי", "זירא", "אמר", "קודם", "חצות", "ולאחר", "חצות", "שנינו"]
def paragraph8 : List String := ["ולרבי", "זירא", "הא", "קתני", "קודם", "שחיטת", "הפסח", "אימא", "קודם", "זמן", "שחיטת", "הפסח"]

def words : List String := paragraph7 ++ paragraph8
abbrev sacrificed (afterSlaughter afterMidday followsZeira : Bool) : Bool := if followsZeira then afterMidday else afterSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["רבה", "אמר"]) else
  if p = «rav-zera» then decide ((words.drop 8).take 3 = ["רבי", "זירא", "אמר"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 1).take 7 = ["רבה", "אמר", "קודם", "שחיטה", "ולאחר", "שחיטה", "שנינו"]) ∧
    (sacrificed s m false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 23).take 5 = ["אימא", "קודם", "זמן", "שחיטת", "הפסח"]) ∧
    (sacrificed s m true = m) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.BeforeOrAfterMidday
