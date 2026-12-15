import VerifiedTalmud.Catalog
/-! 13a:8–10. First flag: the animal is a firstborn; second: it is animal tithe. Ben Azzai’s ruling that it is the owner’s property was said only of the firstborn. First flag: Rabbi Yoḥanan’s explanation; second: the offering is animal tithe. It excludes animal tithe, which is not the owner’s property. -/
namespace Talmud.BenAzzaiOnlyOfTheFirstborn
open Catalog

def paragraph8 : List String := ["רבינא", "מתני", "לה", "אסיפא", "אבא", "יוסי", "בן", "דוסתאי", "אומר", "לא", "אמר", "בן", "עזאי", "אלא", "בבכור", "בלבד", "למעוטי", "מאי"]
def paragraph9 : List String := ["אילימא", "למעוטי", "שלמים", "השתא", "ומה", "בכור", "שקדוש", "מרחם", "ממונו", "הוא", "שלמים", "מבעיא"]
def paragraph10 : List String := ["אמר", "רבי", "יוחנן", "למעוטי", "מעשר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev ownersProperty (firstborn tithe : Bool) : Bool := firstborn && !tithe
abbrev excludes (yochanan tithe : Bool) : Bool := yochanan && tithe

def inPassage (p : Person) : Bool :=
  if p = «abba-yose-b-dostai» then decide ((words.drop 4).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 11).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «abba-yose-b-dostai» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["לא", "אמר", "בן", "עזאי", "אלא", "בבכור", "בלבד"]) ∧
    (ownersProperty true false = true ∧ ownersProperty f true = false ∧ ownersProperty false t = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (y : Bool) :
    (inPassage «abba-yose-b-dostai» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 5 = ["אמר", "רבי", "יוחנן", "למעוטי", "מעשר"]) ∧
    (excludes true true = true ∧ excludes y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BenAzzaiOnlyOfTheFirstborn
