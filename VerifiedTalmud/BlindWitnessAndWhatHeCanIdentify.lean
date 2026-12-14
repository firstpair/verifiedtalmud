import VerifiedTalmud.Catalog
/-! 128a:7–8. Record the direction of the message. Number the objects land 1, a cloak 2 and a bar of metal 3; each view reaches up to its number, and the sender’s ruling allows none. -/
namespace Talmud.BlindWitnessAndWhatHeCanIdentify
open Catalog

def paragraph7 : List String := ["שלח", "ליה", "רבי", "אבא", "לרב", "יוסף", "בר", "חמא", "היה", "יודע", "לו", "בעדות", "קרקע", "עד", "שלא", "נסתמא", "ונסתמא", "פסול"]
def paragraph8 : List String := ["ושמואל", "אמר", "כשר", "אפשר", "דמכוין", "מצרנהא", "אבל", "גלימא", "לא", "ורב", "ששת", "אמר", "אפי'", "גלימא", "אפשר", "דמכוין", "מדת", "ארכו", "ומדת", "רחבו", "אבל", "נסכא", "לא", "ורב", "פפא", "אמר", "אפי'", "נסכא", "אפשר", "דמכוין", "מדת", "משקלותיו"]

def words : List String := paragraph7 ++ paragraph8
abbrev sentTo (p : Person) : Option Person := if p = «rabbi-abba» then some «rav-yosef-b-chama» else none
abbrev reach (p : Person) : Nat := if p = «shmuel-(amora)» then 1 else if p = «rav-sheshet» then 2 else if p = «rav-pappa» then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 4).take 4 = ["לרב", "יוסף", "בר", "חמא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 2 = ["ושמואל", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 27).take 2 = ["ורב", "ששת"]) else
  if p = «rav-pappa» then decide ((words.drop 41).take 2 = ["ורב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 8 = ["שלח", "ליה", "רבי", "אבא", "לרב", "יוסף", "בר", "חמא"]) ∧
    (sentTo «rabbi-abba» = some «rav-yosef-b-chama») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 3 = ["אבל", "גלימא", "לא"] ∧
     (words.drop 38).take 3 = ["אבל", "נסכא", "לא"] ∧
     (words.drop 44).take 2 = ["אפי'", "נסכא"]) ∧
    (reach «rabbi-abba» < reach «shmuel-(amora)» ∧ reach «shmuel-(amora)» < reach «rav-sheshet» ∧ reach «rav-sheshet» < reach «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlindWitnessAndWhatHeCanIdentify
