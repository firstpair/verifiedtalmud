import VerifiedTalmud.Catalog
/-! 6b:4–5. The flag marks Rabbi Meir’s view (otherwise Rabbi Yehuda’s), the string names the topic. For Rabbi Yehuda the ten handbreadths have no verse and so come from Sinai; Rabbi Meir derives them from verses (his cubits of six handbreadths), so the Gemara asks what the halakha from Sinai teaches for him. The abbreviation ר"מ is Rabbi Meir. It teaches extension (gode), joining (lavud) and the curved wall, which are not written in the Torah; the model lists the three. -/
namespace Talmud.HalakhaFromSinaiOnPartitions
open Catalog

def paragraph4 : List String := ["מחיצין", "הא", "דאמרן", "הניחא", "לרבי", "יהודה", "אלא", "לר\"מ", "מאי", "איכא", "למימר"]
def paragraph5 : List String := ["כי", "אתאי", "הלכתא", "לגוד", "ולבוד", "ודופן", "עקומה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev sinaiCovers (meir : Bool) (topic : String) : Bool := if topic = "ten handbreadths" then !meir else decide (topic = "gode" ∨ topic = "lavud" ∨ topic = "curved wall")
abbrev otherHalakhot : List String := ["gode", "lavud", "curved wall"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["לרבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["לר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 8 = ["הניחא", "לרבי", "יהודה", "אלא", "לר\"מ", "מאי", "איכא", "למימר"]) ∧
    (sinaiCovers false "ten handbreadths" = true ∧ sinaiCovers true "ten handbreadths" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 7 = ["כי", "אתאי", "הלכתא", "לגוד", "ולבוד", "ודופן", "עקומה:"]) ∧
    (sinaiCovers true "lavud" = true ∧ sinaiCovers true "curved wall" = true ∧ otherHalakhot.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaFromSinaiOnPartitions
