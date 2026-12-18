import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 109a:12–13. The flag marks an offering brought outside the Temple. In Rabbi Yoḥanan’s ruling the vow is discharged in either case. The supporting teaching repeats both consequences for a different pair of places. -/
namespace Talmud.OfferingInWrongPlace
open Catalog

def paragraph12 : List String := ["ואף", "רבי", "יוחנן", "סבר", "לה", "להא", "דרב", "המנונא", "דאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "הרי", "עלי", "עולה", "שאקריבנה", "בבית", "חוניו", "והקריבה", "בארץ", "ישראל", "יצא", "וענוש", "כרת"]
def paragraph13 : List String := ["תניא", "נמי", "הכי", "הרי", "עלי", "עולה", "שאקריבנה", "במדבר", "והקריבה", "בעבר", "הירדן", "יצא", "וענוש", "כרת:"]

def words : List String := paragraph12 ++ paragraph13
abbrev fulfilled (_outside : Bool) := true
abbrev karet (outside : Bool) := outside

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph12.drop 6).take 2 = ["דרב", "המנונא"]) else
  if p = «חוניו» then decide ((paragraph12.drop 21).take 1 = ["חוניו"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «חוניו» = true) ∧
    ((inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 12 = ["הרי", "עלי", "עולה", "שאקריבנה", "בבית", "חוניו", "והקריבה", "בארץ", "ישראל", "יצא", "וענוש", "כרת"]) ∧
    (fulfilled o = true ∧ (karet o = true ↔ o = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «חוניו» = true) ∧
    ((inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 8 = ["שאקריבנה", "במדבר", "והקריבה", "בעבר", "הירדן", "יצא", "וענוש", "כרת:"]) ∧
    (fulfilled true = true ∧ karet true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingInWrongPlace
