import VerifiedTalmud.Catalog
/-! 118b:2–3. Rabbi Yosei son of Rabbi Ḥanina compares them to fish hidden by the water. Ulla reads “lived” as living in their portion. Twelve spies were sent and two survived. -/
namespace Talmud.SpiesShareAndTheEye
open Catalog

def paragraph2 : List String := ["ר'", "יוסי", "ברבי", "חנינא", "אמר", "מהכא", "(בראשית", "מח,", "טז)", "וידגו", "לרוב", "בקרב", "הארץ", "מה", "דגים", "שבים", "מים", "מכסים", "עליהם", "ואין", "העין", "שולטת", "בהם", "אף", "זרעו", "של", "יוסף", "אין", "העין", "שולטת", "בהם:"]
def paragraph3 : List String := ["מרגלים", "יהושע", "וכלב", "נטלו", "חלקם:", "מנהני", "מילי", "אמר", "עולא", "דאמר", "קרא", "(במדבר", "יד,", "לח)", "ויהושע", "בן", "נון", "וכלב", "בן", "יפנה", "חיו", "מן", "האנשים", "ההם", "מאי", "חיו", "אילימא", "חיו", "ממש", "והא", "כתיב", "קרא", "אחרינא", "(במדבר", "כו,", "סה)", "ולא", "נותר", "מהם", "איש", "כי", "אם", "כלב", "בן", "יפונה", "ויהושע", "בן", "נון", "אלא", "מאי", "חיו", "שחיו", "בחלקם:"]

def words : List String := paragraph2 ++ paragraph3
abbrev eyeHasPower (hidden josephsSeed : Bool) := !hidden && !josephsSeed
abbrev sharesTaken (spies survivors : Nat) : Nat := spies - survivors

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «joseph» then decide ((words.drop 26).take 1 = ["יוסף"]) else
  if p = «ulla» then decide ((words.drop 39).take 1 = ["עולא"]) else
  if p = «joshua» then decide ((words.drop 32).take 1 = ["יהושע"]) else
  if p = «caleb» then decide ((words.drop 33).take 1 = ["וכלב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «joseph» = true ∧
     inPassage «ulla» = true ∧
     inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 19).take 4 = ["ואין", "העין", "שולטת", "בהם"]) ∧
    (eyeHasPower h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «joseph» = true ∧
     inPassage «ulla» = true ∧
     inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 55).take 5 = ["מאי", "חיו", "אילימא", "חיו", "ממש"]) ∧
    (sharesTaken 12 2 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpiesShareAndTheEye
