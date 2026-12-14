import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 119b:4–6. Three months for herself and nine for her rival’s possible pregnancy; then she performs ḥalitza in any case. none stands for an indefinite wait. Abaye bar Avin and Rabbi Ḥanina bar Avin: a decree lest the offspring be viable, so that her ḥalitza would need a public announcement for the priesthood. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.WaitingForTheRivalWife
open Catalog

def paragraph4 : List String := ["אמר", "זעירי", "לעצמה", "שלשה", "חדשים", "לחברתה", "תשעה", "וחולצת", "ממה", "נפשך"]
def paragraph5 : List String := ["רבי", "חנינא", "אמר", "לעצמה", "שלשה", "לחברתה", "לעולם", "ותחלוץ", "ממה", "נפשך"]
def paragraph6 : List String := ["אביי", "בר", "אבין", "ורבי", "חנינא", "בר", "אבין", "אמרי", "תרוייהו", "גזירה", "שמא", "יהא", "ולד", "בן", "קיימא", "ונמצא", "אתה", "מצריכה", "כרוז", "לכהונה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev ownWait : Nat := 3
abbrev fellowWait (byZeiri : Bool) : Option Nat := if byZeiri then some 9 else none

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 0).take 2 = ["אמר", "זעירי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 3 = ["רבי", "חנינא", "אמר"]) else
  if p = «abaye-b-avin» then decide ((words.drop 20).take 3 = ["אביי", "בר", "אבין"]) else
  if p = «rabbi-hanina-b-avin» then decide ((words.drop 23).take 4 = ["ורבי", "חנינא", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «abaye-b-avin» = true ∧
     inPassage «rabbi-hanina-b-avin» = true ∧
     (words.drop 2).take 5 = ["לעצמה", "שלשה", "חדשים", "לחברתה", "תשעה"]) ∧
    (ownWait = 3 ∧ fellowWait true = some 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «abaye-b-avin» = true ∧
     inPassage «rabbi-hanina-b-avin» = true ∧
     (words.drop 29).take 6 = ["גזירה", "שמא", "יהא", "ולד", "בן", "קיימא"]) ∧
    (fellowWait false = none ∧ ownWait < 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitingForTheRivalWife
