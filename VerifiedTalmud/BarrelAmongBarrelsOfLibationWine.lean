import VerifiedTalmud.Catalog
/-! 71b:7–8. The first flag marks a barrel mixed among barrels rather than wine mixed into wine; the second applies Rav’s limit. The halakha follows Rabban Shimon ben Gamliel only for a barrel among barrels. -/
namespace Talmud.BarrelAmongBarrelsOfLibationWine
open Catalog

def paragraph7 : List String := ["וכמאן", "דלא", "כרשב\"ג", "דאי", "רשב\"ג", "האמר", "ימכר", "כולו", "לעובדי", "כוכבים", "חוץ", "מדמי", "יין", "נסך", "שבו"]
def paragraph8 : List String := ["מידי", "הוא", "טעמא", "אלא", "לרב", "האמר", "רב", "הלכה", "כרשב\"ג", "חבית", "בחבית", "אבל", "לא", "יין", "ביין"]

def words : List String := paragraph7 ++ paragraph8
abbrev sellAllButValue (barrelInBarrels ravRuling : Bool) : Bool := !ravRuling || barrelInBarrels

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 21).take 1 = ["רב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 9 = ["ימכר", "כולו", "לעובדי", "כוכבים", "חוץ", "מדמי", "יין", "נסך", "שבו"]) ∧
    (sellAllButValue b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 24).take 6 = ["חבית", "בחבית", "אבל", "לא", "יין", "ביין"]) ∧
    (sellAllButValue b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BarrelAmongBarrelsOfLibationWine
