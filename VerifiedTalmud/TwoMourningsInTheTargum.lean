import VerifiedTalmud.Catalog
/-! 3a:9–10. The flags mark a book of the Prophets and an obscure passage. The Torah is clear, so its translation revealed nothing hidden; the Prophets have obscure passages that the translation revealed. The verse speaks of two mournings: for Ahab son of Omri, killed by Hadadrimmon son of Tavrimmon (not in the catalog), and for Josiah son of Amon, killed by Pharaoh the lame, taken to be Pharaoh Necho. -/
namespace Talmud.TwoMourningsInTheTargum
open Catalog

def paragraph9 : List String := ["מאי", "שנא", "דאורייתא", "דלא", "אזדעזעה", "ואדנביאי", "אזדעזעה", "דאורייתא", "מיפרשא", "מלתא", "דנביאי", "איכא", "מילי", "דמיפרשן", "ואיכא", "מילי", "דמסתמן", "דכתיב", "(זכריה", "יב,", "יא)", "ביום", "ההוא", "יגדל", "המספד", "בירושלם", "כמספד", "הדדרימון", "בבקעת", "מגידון"]
def paragraph10 : List String := ["ואמר", "רב", "יוסף", "אלמלא", "תרגומא", "דהאי", "קרא", "לא", "ידענא", "מאי", "קאמר", "ביומא", "ההוא", "יסגי", "מספדא", "בירושלים", "כמספדא", "דאחאב", "בר", "עמרי", "דקטל", "יתיה", "הדדרימון", "בן", "טברימון", "ברמות", "גלעד", "וכמספדא", "דיאשיה", "בר", "אמון", "דקטל", "יתיה", "פרעה", "חגירא", "בבקעת", "מגידו"]

def words : List String := paragraph9 ++ paragraph10
abbrev quakes (prophets obscure : Bool) : Bool := prophets && obscure
abbrev mourned : List Person := [«ahab», «josiah»]
abbrev slainBy (p : Person) : Option Person := if p = «josiah» then some «pharaoh-necho-ii» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 3 = ["ואמר", "רב", "יוסף"]) else
  if p = «ahab» then decide ((words.drop 47).take 1 = ["דאחאב"]) else
  if p = «omri» then decide ((words.drop 49).take 1 = ["עמרי"]) else
  if p = «josiah» then decide ((words.drop 58).take 1 = ["דיאשיה"]) else
  if p = «amon» then decide ((words.drop 60).take 1 = ["אמון"]) else
  if p = «pharaoh-necho-ii» then decide ((words.drop 63).take 1 = ["פרעה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ahab» = true ∧
     inPassage «omri» = true ∧
     inPassage «josiah» = true ∧
     inPassage «amon» = true ∧
     inPassage «pharaoh-necho-ii» = true ∧
     (words.drop 7).take 10 = ["דאורייתא", "מיפרשא", "מלתא", "דנביאי", "איכא", "מילי", "דמיפרשן", "ואיכא", "מילי", "דמסתמן"]) ∧
    (quakes false o = false ∧ quakes true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ahab» = true ∧
     inPassage «omri» = true ∧
     inPassage «josiah» = true ∧
     inPassage «amon» = true ∧
     inPassage «pharaoh-necho-ii» = true ∧
     (words.drop 57).take 8 = ["וכמספדא", "דיאשיה", "בר", "אמון", "דקטל", "יתיה", "פרעה", "חגירא"]) ∧
    (mourned.length = 2 ∧ slainBy «josiah» = some «pharaoh-necho-ii» ∧ slainBy «ahab» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMourningsInTheTargum
