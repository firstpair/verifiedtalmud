import VerifiedTalmud.Catalog
/-! 9b:14–16. Code 1 is the deep (the ocean), code 2 the waters above. Rabbi Yehoshua holds rain comes from above. The deep filled the storehouses, as Rabbi Eliezer holds that the clouds drink from the ocean. Rabbi Ḥanina is the Amora, bar Ḥama. -/
namespace Talmud.UpperChambersAndTheDeep
open Catalog

def paragraph14 : List String := ["כמאן", "אזלא", "הא", "דכתיב", "(תהלים", "קד,", "יג)", "משקה", "הרים", "מעליותיו", "וא\"ר", "יוחנן", "מעליותיו", "של", "הקב\"ה", "כמאן", "כרבי", "יהושע"]
def paragraph15 : List String := ["ור'", "אליעזר", "כיון", "דסלקי", "להתם", "משקה", "מעליותיו", "קרי", "להו", "דאי", "לא", "תימא", "הכי", "(דברים", "כח,", "כד)", "אבק", "ועפר", "מן", "השמים", "היכי", "משכחת", "לה", "אלא", "כיון", "דמדלי", "להתם", "מן", "השמים", "קרי", "ליה", "הכא", "נמי", "כיון", "דסלקי", "להתם", "מעליותיו", "קרי", "ליה"]
def paragraph16 : List String := ["כמאן", "אזלא", "[הא]", "דא\"ר", "חנינא", "(תהלים", "לג,", "ז)", "כונס", "כנד", "מי", "הים", "נותן", "באוצרות", "תהומות", "מי", "גרם", "לאוצרות", "שיתמלאו", "בר", "תהומות", "כרבי", "אליעזר", "ור'", "יהושע", "ההוא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev rainSource (p : Person) : Nat := if p = «rabbi-yehoshua-b-hananyah» then 2 else if p = «rabbi-eliezer-b-hyrcanus» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["וא\"ר", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 2 = ["כרבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["ור'", "אליעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 60).take 2 = ["דא\"ר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 15).take 3 = ["כמאן", "כרבי", "יהושע"]) ∧
    (rainSource «rabbi-yehoshua-b-hananyah» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 72).take 8 = ["מי", "גרם", "לאוצרות", "שיתמלאו", "בר", "תהומות", "כרבי", "אליעזר"]) ∧
    (rainSource «rabbi-eliezer-b-hyrcanus» = 1 ∧ rainSource «rabbi-eliezer-b-hyrcanus» ≠ rainSource «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperChambersAndTheDeep
