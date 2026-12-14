import VerifiedTalmud.Catalog
/-! 77b:6–7. Rabbi Elazar fears another fetus only when no fetus came out with the placenta; Rabbi Yoḥanan fears it in both cases. The flags mark Rabbi Yoḥanan’s view and a fetus with the placenta. Rabbi Yirmeya says Rabbi Elazar stated it as a stringency, so in his version the concern holds whether or not a fetus came out. -/
namespace Talmud.PlacentaAndAnotherFetus
open Catalog

def paragraph6 : List String := ["שליא", "שיצתה:", "א\"ר", "אלעזר", "לא", "שנו", "אלא", "שאין", "עמה", "ולד", "אבל", "יש", "עמה", "ולד", "אין", "חוששין", "לולד", "אחר", "ור'", "יוחנן", "אמר", "בין", "אין", "עמה", "ולד", "בין", "יש", "עמה", "ולד", "חוששין", "לולד", "אחר"]
def paragraph7 : List String := ["איני", "והא", "א\"ר", "ירמיה", "לחומרא", "אמרה", "ר'", "אלעזר"]

def words : List String := paragraph6 ++ paragraph7
abbrev concern (yohananView fetusWithIt : Bool) : Bool := yohananView || !fetusWithIt
abbrev concernElazar (yirmeyaVersion fetusWithIt : Bool) : Bool := yirmeyaVersion || !fetusWithIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 35).take 1 = ["ירמיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 4).take 6 = ["לא", "שנו", "אלא", "שאין", "עמה", "ולד"]) ∧
    (concern false false = true ∧ concern false true = false ∧ concern true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 36).take 2 = ["לחומרא", "אמרה"]) ∧
    (concernElazar true f = true ∧ concernElazar false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PlacentaAndAnotherFetus
