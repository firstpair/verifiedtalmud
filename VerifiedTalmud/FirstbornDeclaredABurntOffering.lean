import VerifiedTalmud.Catalog
/-! 25a:6–8. The flags mark that the burnt offering is holier and that the firstborn’s holiness begins in the womb. Rav Amram asks Rav Sheshet: as each part emerges it may become wholly burnt. The flags are as before. On the other side of the dilemma the firstborn’s sanctity comes from the womb, before the declaration. -/
namespace Talmud.FirstbornDeclaredABurntOffering
open Catalog

def paragraph6 : List String := ["א\"ל", "רב", "עמרם", "לרב", "ששת", "אמר", "על", "הבכור", "עם", "יציאת", "רובו", "עולה", "עולה", "הוי", "או", "בכור", "הוי"]
def paragraph7 : List String := ["עולה", "הוי", "דכל", "פורתא", "ופורתא", "דקא", "נפיק", "הוא", "כליל", "או", "בכור", "הוי", "דכל", "פורתא", "ופורתא", "דקא", "נפיק", "במילתיה", "הוא"]
def paragraph8 : List String := ["ל\"א", "שכן", "קדושה", "חיילא", "עליה", "או", "דלמא", "בכור", "הוי", "שכן", "קדושתו", "מרחם"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev burntStatus (burntHolier holinessFromWomb : Bool) : Bool := burntHolier && !holinessFromWomb

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 4 = ["רב", "עמרם", "לרב", "ששת"]) else
  if p = «rav-sheshet» then decide ((words.drop 3).take 3 = ["לרב", "ששת", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 17).take 9 = ["עולה", "הוי", "דכל", "פורתא", "ופורתא", "דקא", "נפיק", "הוא", "כליל"]) ∧
    (burntStatus true false = true ∧ burntStatus false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 45).take 3 = ["שכן", "קדושתו", "מרחם"]) ∧
    (burntStatus b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstbornDeclaredABurntOffering
