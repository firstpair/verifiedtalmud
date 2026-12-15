import VerifiedTalmud.Catalog
/-! 72b:25–26. First flag: the priest is the son of a divorcée or of a ḥalutza; second: the view of Rabbi Yehoshua (the Tanna Rabbi Yehoshua ben Ḥananya). The same flags. Eating teruma is called service, and Rabbi Yehoshua validates the service of a profaned priest, citing “accept the work of his hands”. -/
namespace Talmud.ServiceOfTheProfanedPriest
open Catalog

def paragraph25 : List String := ["אי", "נמי", "שאני", "תרומה", "דאיקרי", "עבודה", "ועבודה", "רחמנא", "אכשר"]
def paragraph26 : List String := ["דתנן", "היה", "עומד", "ומקריב", "ונודע", "שהוא", "בן", "גרושה", "או", "בן", "חלוצה", "כל", "הקרבנות", "כולן", "שהקריב", "על", "גבי", "המזבח", "פסולין", "ור'", "יהושע", "מכשיר", "ואמרינן", "מ\"ט", "דר'", "יהושע", "דכתיב", "(דברים", "לג,", "יא)", "ברך", "ה'", "חילו", "ופועל", "ידיו", "תרצה"]

def words : List String := paragraph25 ++ paragraph26
abbrev valid (profaned yehoshuaView : Bool) : Bool := !profaned || yehoshuaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 29).take 1 = ["יהושע"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 8 = ["כל", "הקרבנות", "כולן", "שהקריב", "על", "גבי", "המזבח", "פסולין"]) ∧
    (valid true false = false ∧ valid false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 3 = ["ועבודה", "רחמנא", "אכשר"]) ∧
    (valid true true = true ∧ valid false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ServiceOfTheProfanedPriest
