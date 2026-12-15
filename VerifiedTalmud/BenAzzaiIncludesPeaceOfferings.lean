import VerifiedTalmud.Catalog
/-! 13a:3–6. Kind 0 is a peace offering, 1 a firstborn, 2 an animal tithe; the flag marks the view that excludes the tithe. Ben Azzai includes peace offerings, and a firstborn all the more. Rabbi Yoḥanan explains that Ben Azzai excludes the animal tithe, which is not the owner’s property. -/
namespace Talmud.BenAzzaiIncludesPeaceOfferings
open Catalog

def paragraph3 : List String := ["גופא", "(ויקרא", "ה,", "כא)", "ומעלה", "מעל", "בה'", "לרבות", "קדשים", "קלים", "שהם", "ממונו", "דברי", "רבי", "יוסי", "הגלילי", "בן", "עזאי", "אומר", "לרבות", "את", "השלמים", "אבא", "יוסי", "בן", "דוסתאי", "אומר", "לא", "אמר", "בן", "עזאי", "אלא", "בבכור", "בלבד"]
def paragraph4 : List String := ["אמר", "מר", "בן", "עזאי", "אומר", "לרבות", "את", "השלמים", "למעוטי", "מאי"]
def paragraph5 : List String := ["אילימא", "למעוטי", "בכור", "השתא", "ומה", "שלמים", "שטעונים", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק", "אמרת", "ממון", "בעלים", "הוא", "בכור", "מבעיא"]
def paragraph6 : List String := ["אלא", "אמר", "רבי", "יוחנן", "למעוטי", "מעשר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev ownersProperty (excludeTithe : Bool) (kind : Nat) : Bool := !(excludeTithe && kind == 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 12).take 4 = ["דברי", "רבי", "יוסי", "הגלילי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 16).take 3 = ["בן", "עזאי", "אומר"]) else
  if p = «abba-yose-b-dostai» then decide ((words.drop 22).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 63).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 6 = ["בן", "עזאי", "אומר", "לרבות", "את", "השלמים"]) ∧
    (ownersProperty true 0 = true ∧ ownersProperty true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 6 = ["אלא", "אמר", "רבי", "יוחנן", "למעוטי", "מעשר"]) ∧
    (ownersProperty true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenAzzaiIncludesPeaceOfferings
