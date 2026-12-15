import VerifiedTalmud.Catalog
/-! 48b:6–8. The amount is counted in half-sela: five sela are ten halves. All agree the Torah demands five and not half of five, so any share below ten halves, such as the two and a half sela of the statement of Rav Asi and Rav Pappa, yields nothing. Rav Asi is left unnamed: the catalog has two Amoraim of that name. If it is not known which son is the firstborn (first flag false) and each son can deflect the priest by saying he is not the firstborn (second flag), the priest collects nothing. ר"מ is Rabbi Meir and ר' יהודה the Tanna Rabbi Yehuda, the disputants of the mishna. -/
namespace Talmud.FiveNotHalfOfFive
open Catalog

def paragraph6 : List String := ["אלא", "דכולי", "עלמא", "חמש", "ולא", "חצי", "חמש", "והכא", "בדרב", "אסי", "ורב", "פפא", "קמיפלגי"]
def paragraph7 : List String := ["ואיכא", "דמתני", "ליה", "אסיפא", "נתחייבו", "הנכסים", "דמית", "האב", "אימת", "אילימא", "דמית", "לאחר", "שלשים", "מכלל", "דר\"מ", "סבר", "כי", "חלקו", "פטורין", "הא", "אישתעבדי", "להו", "נכסי"]
def paragraph8 : List String := ["אלא", "בתוך", "שלשים", "כי", "חלקו", "אמאי", "מחייב", "ר'", "יהודה", "ליזיל", "לגבי", "האי", "לידחייה", "וגבי", "האי", "ולידחייה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev collectible (halfSelas : Nat) := if halfSelas ≥ 10 then 10 else 0
abbrev priestCollects (firstbornKnown eachCanDeflect : Bool) := firstbornKnown || !eachCanDeflect

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["ורב", "פפא"]) else
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["דר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 6 = ["דכולי", "עלמא", "חמש", "ולא", "חצי", "חמש"]) ∧
    (h < 10 → collectible h = 0) := by
  refine ⟨by decide, ?_⟩
  intro hh; unfold collectible; split <;> omega

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 7 = ["ליזיל", "לגבי", "האי", "לידחייה", "וגבי", "האי", "ולידחייה"]) ∧
    (priestCollects false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FiveNotHalfOfFive
