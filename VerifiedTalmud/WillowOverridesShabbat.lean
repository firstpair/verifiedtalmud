import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43b:2–3. The flags mark the willow (rather than the lulav) and the seventh day. Rabbi Yoḥanan: to publicize that it is from the Torah. Same flags. The lulav is held back by Rabbah’s decree lest one carry it; it never overrides in this scheme. -/
namespace Talmud.WillowOverridesShabbat
open Catalog

def paragraph2 : List String := ["ערבה", "שבעה", "כיצד:", "ערבה", "בשביעי", "מ\"ט", "דחיא", "שבת", "א\"ר", "יוחנן", "כדי", "לפרסמה", "שהיא", "מן", "התורה", "אי", "הכי", "לולב", "נמי", "לידחי", "כדי", "לפרסמו", "שהוא", "מן", "התורה"]
def paragraph3 : List String := ["לולב", "גזרה", "משום", "דרבה", "אי", "הכי", "ערבה", "נמי", "נגזור", "ערבה", "שלוחי", "בית", "דין", "מייתי", "לה", "לולב", "לכל", "מסור"]

def words : List String := paragraph2 ++ paragraph3
abbrev overridesShabbat (willow seventhDay : Bool) : Bool := willow && seventhDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((paragraph3.drop 3).take 1 = ["דרבה"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbah-b-nachmani» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["כדי", "לפרסמה", "שהיא", "מן", "התורה"]) ∧
    (overridesShabbat true s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (participant «rabbah-b-nachmani» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["לולב", "גזרה", "משום", "דרבה"]) ∧
    (overridesShabbat false s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WillowOverridesShabbat
