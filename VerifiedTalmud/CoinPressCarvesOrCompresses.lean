import VerifiedTalmud.Catalog
/-! 20a:15–16. The first flag says the press carves away the background, the second that the surrounding area was chiseled. On either flag the image stands out. If the press carves, the dinar image is made by removing the surround, yet the frontplate is said to be like the dinars and not like them; with neither carving nor chiseling nothing stands out. -/
namespace Talmud.CoinPressCarvesOrCompresses
open Catalog

def paragraph15 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "רושמא", "מיחרץ", "חריץ", "או", "כנופי", "מכניף", "אמר", "ליה", "מיחרץ", "חריץ"]
def paragraph16 : List String := ["איתיביה", "לא", "היה", "כתבו", "שוקע", "אלא", "בולט", "כדינרי", "זהב", "ואי", "סלקא", "דעתך", "מיחרץ", "חריץ"]

def words : List String := paragraph15 ++ paragraph16
abbrev raised (pressCarves surroundChiseled : Bool) : Bool := pressCarves || surroundChiseled

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["רושמא", "מיחרץ", "חריץ", "או", "כנופי", "מכניף"]) ∧
    (raised true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 5 = ["ואי", "סלקא", "דעתך", "מיחרץ", "חריץ"]) ∧
    (raised false false = false ∧ raised false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoinPressCarvesOrCompresses
