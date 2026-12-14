import VerifiedTalmud.Catalog
/-! 12a:2–4. The verse speaks of the waste of the floor and the winepress, which is not food and cannot become impure. The flags mark waste and susceptibility to impurity. A winepress is named and its contents (wine) cannot serve as roofing, so the verse must mean waste. Rabbi Yirmeya’s congealed wine of Senir would make the contents roofable and undo the proof. -/
namespace Talmud.WasteOfFloorAndWinepress
open Catalog

def paragraph2 : List String := ["כי", "אתא", "רבין", "אמר", "ר'", "יוחנן", "אמר", "קרא", "(דברים", "טז,", "יג)", "באספך", "מגרנך", "ומיקבך", "בפסולת", "גורן", "ויקב", "הכתוב", "מדבר"]
def paragraph3 : List String := ["ואימא", "גורן", "עצמו", "ויקב", "עצמו", "א\"ר", "זירא", "יקב", "כתיב", "כאן", "ואי", "אפשר", "לסכך", "בו"]
def paragraph4 : List String := ["מתקיף", "לה", "רבי", "ירמיה", "ואימא", "יין", "קרוש", "הבא", "משניר", "שהוא", "דומה", "לעיגולי", "דבילה", "אמר", "רבי", "זירא", "הא", "מלתא", "הוה", "בידן", "ואתא", "ר'", "ירמיה", "ושדא", "ביה", "נרגא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fitRoofing (isWaste susceptible : Bool) : Bool := isWaste && !susceptible
abbrev readsAsWaste (contentsRoofable verseNamesWinepress : Bool) : Bool := verseNamesWinepress && !contentsRoofable

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 47).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 35).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 5 = ["בפסולת", "גורן", "ויקב", "הכתוב", "מדבר"]) ∧
    (fitRoofing true false = true ∧ fitRoofing false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 26).take 7 = ["יקב", "כתיב", "כאן", "ואי", "אפשר", "לסכך", "בו"]) ∧
    (readsAsWaste false true = true ∧ readsAsWaste true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WasteOfFloorAndWinepress
