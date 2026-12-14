import VerifiedTalmud.Catalog
/-! 18a:12–13. Take the theft as five hundred and his value as one thousand. The flags record that the master holds a pearl and that he would receive only a note for it. -/
namespace Talmud.HalfTheftAndPearl
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "בהא", "זכנהו", "ר\"א", "לרבנן", "דמאי", "שנא", "גניבו", "חמש", "מאות", "ושוה", "אלף", "דאין", "נמכר", "דנמכר", "כולו", "אמר", "רחמנא", "ולא", "חציו", "ה\"נ", "נמכר", "בגניבתו", "אמר", "רחמנא", "ולא", "נמכר", "בחצי", "גניבתו:"]
def paragraph13 : List String := ["ומפדין", "אותה", "בעל", "כרחו:", "סבר", "רבא", "למימר", "בעל", "כרחיה", "דאדון", "א\"ל", "אביי", "מאי", "ניהו", "דכתבנא", "ליה", "שטרא", "אדמיה", "אמאי", "נקיט", "מרגניתא", "בידיה", "יהיבנא", "ליה", "חספא"]

def words : List String := paragraph12 ++ paragraph13
abbrev shortchanged (holdsPearl givenNote : Bool) := holdsPearl && givenNote

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "בהא"]) else
  if p = «abaye» then decide ((words.drop 41).take 2 = ["אביי", "מאי"]) else
  false

theorem textualCase (t v : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["גניבו", "חמש", "מאות", "ושוה", "אלף"]) ∧
    (t = 500 → v = 1000 → 2 * t = v ∧ t < v) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 48).take 7 = ["אמאי", "נקיט", "מרגניתא", "בידיה", "יהיבנא", "ליה", "חספא"]) ∧
    (shortchanged p n = true ↔ p = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

end Talmud.HalfTheftAndPearl
