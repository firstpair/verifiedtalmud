import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:1–2. Months are numbered from Tishrei (1) so Kislev is 3 and Nisan 7. Rav Pappa’s verbal analogy places both in the twentieth year of Artaxerxes; that fits a year starting in Tishrei, not one starting in Nisan, if Kislev came first. Counting months from Nisan (0), Kislev is month 8, so a Nisan event followed by a Kislev event also fits one year reckoned from Nisan; the proof would fail. -/
namespace Talmud.TwentiethYearOfArtaxerxes
open Catalog

def paragraph1 : List String := ["למנינא", "אחרינא", "הוא", "אמר", "רב", "פפא", "שנת", "עשרים", "שנת", "עשרים", "לגזירה", "שוה", "מה", "התם", "לארתחשסתא", "אף", "הכא", "לארתחשסתא"]
def paragraph2 : List String := ["וממאי", "דמעשה", "דכסליו", "קדים", "דילמא", "מעשה", "דניסן", "קדים"]

def words : List String := paragraph1 ++ paragraph2
abbrev sameYear (newYearMonth kislev nisan : Nat) : Bool := (decide (kislev < newYearMonth)) == (decide (nisan < newYearMonth))
abbrev sameNisanYear (first second : Nat) : Bool := decide (first ≤ second ∧ second < 12)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  if p = «artaxerxes» then decide ((words.drop 14).take 1 = ["לארתחשסתא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «artaxerxes» = true ∧
     (words.drop 6).take 6 = ["שנת", "עשרים", "שנת", "עשרים", "לגזירה", "שוה"]) ∧
    (sameYear 1 3 7 = true ∧ sameYear 7 3 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «artaxerxes» = true ∧
     (words.drop 22).take 4 = ["דילמא", "מעשה", "דניסן", "קדים"]) ∧
    (sameNisanYear 0 8 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentiethYearOfArtaxerxes
