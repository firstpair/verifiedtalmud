import VerifiedTalmud.Catalog
/-! 48b:9–11. Rabbi Yehuda says one log was poured on each of all eight days; the total is the number of days times one log. The first flag says the wine opening is wide, the second that the water opening is narrow. Wine is thick and water thin, so both basins empty at once only when both hold; the Gemara shows that Rabbi Yehuda, who speaks of wide and narrow mouths, uses other words, so the mishna follows the Rabbis. -/
namespace Talmud.WineThickWaterThinBasins
open Catalog

def paragraph9 : List String := ["ומנוקבים", "כמין", "ב'", "חוטמין", "וכו':", "לימא", "מתניתין", "ר'", "יהודה", "היא", "ולא", "רבנן", "דתנן", "רבי", "יהודה", "אומר", "בלוג", "היה", "מנסך", "כל", "שמונה", "דאי", "רבנן", "כי", "הדדי", "נינהו"]
def paragraph10 : List String := ["אפי'", "תימא", "רבנן", "חמרא", "סמיך", "מיא", "קליש"]
def paragraph11 : List String := ["הכי", "נמי", "מסתברא", "דאי", "רבי", "יהודה", "רחב", "וקצר", "אית", "ליה", "דתניא", "רבי", "יהודה", "אומר", "שני", "קשוואות", "היו", "שם", "אחד", "של", "מים", "ואחד", "של", "יין", "של", "יין", "פיה", "רחב", "של", "מים", "פיה", "קצר", "כדי", "שיהו", "שניהם", "כלין", "בבת", "אחת", "ש\"מ:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev logsPoured (days perDay : Nat) : Nat := days * perDay
abbrev endTogether (wineWide waterNarrow : Bool) : Bool := wineWide && waterNarrow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["בלוג", "היה", "מנסך", "כל", "שמונה"]) ∧
    (logsPoured 8 1 = 8 ∧ logsPoured d 1 = d) := by
  refine ⟨by decide, ?_⟩
  unfold logsPoured
  omega

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 4 = ["חמרא", "סמיך", "מיא", "קליש"]) ∧
    (endTogether true true = true ∧ endTogether w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WineThickWaterThinBasins
