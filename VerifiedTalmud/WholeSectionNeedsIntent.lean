import VerifiedTalmud.Catalog
/-! 13b:1–2. The first flag marks the narrower view that only the first verse needs intent. The tanna the ruling follows appears only as an abbreviation and is not named. -/
namespace Talmud.WholeSectionNeedsIntent
open Catalog

def paragraph1 : List String := ["(דברים", "ו,", "ו)", "אשר", "אנכי", "מצוך", "היום", "על", "לבבך", "מכאן", "אתה", "למד", "שכל", "הפרשה", "כולה", "צריכה", "כוונה"]
def paragraph2 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "הלכה", "כר\"ע"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsIntent (firstVerseOnly inFirstVerse : Bool) := !firstVerseOnly || inFirstVerse
abbrev inNameOf (p : Person) : Option Person := if p = «rabbah-bar-bar-chanah» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 18).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["יוחנן", "הלכה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["שכל", "הפרשה", "כולה", "צריכה", "כוונה"]) ∧
    (needsIntent false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 6 = ["אמר", "רבה", "בר", "בר", "חנה", "אמר"]) ∧
    (inNameOf «rabbah-bar-bar-chanah» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WholeSectionNeedsIntent
