import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 51b:18–20. Cases are numbered: 1 vegetables, 2 water, 3 mitzvot. The first flag says one blesses after vegetables, the second after water. Normally it adds vegetables; for Rabbi Yitzḥak, who blesses after vegetables, it adds water. Rav Pappa blesses after water, and the model assumes he also follows the view that blesses after vegetables; then the clause adds mitzvot, blessed before and not after. -/
namespace Talmud.BlessingBeforeButNotAfter
open Catalog

def paragraph18 : List String := ["מתני׳", "כל", "הטעון", "ברכה", "לאחריו", "טעון", "ברכה", "לפניו", "ויש", "שטעון", "ברכה", "לפניו", "ואין", "טעון", "ברכה", "לאחריו"]
def paragraph19 : List String := ["גמ׳", "לאתויי", "מאי", "לאתויי", "ירק", "ולרבי", "יצחק", "דמברך", "אירק", "לאתויי", "מאי", "לאתויי", "מיא"]
def paragraph20 : List String := ["ולרב", "פפא", "דמברך", "אמיא", "לאתויי", "מאי", "לאתויי", "מצות", "ולבני", "מערבא", "דמברכי", "בתר", "דסליקו", "תפילייהו", "אשר", "קדשנו", "במצותיו", "וצונו", "לשמור", "חוקיו", "לאתויי", "מאי", "לאתויי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev addedCase (afterVegetables afterWater : Bool) : Nat := if !afterVegetables then 1 else if !afterWater then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 3 = ["ולרב", "פפא", "דמברך"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph19.drop 5).take 2 = ["ולרבי", "יצחק"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     (words.drop 19).take 6 = ["לאתויי", "ירק", "ולרבי", "יצחק", "דמברך", "אירק"]) ∧
    (addedCase false w = 1 ∧ addedCase true false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     (words.drop 29).take 8 = ["ולרב", "פפא", "דמברך", "אמיא", "לאתויי", "מאי", "לאתויי", "מצות"]) ∧
    (addedCase true true = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingBeforeButNotAfter
