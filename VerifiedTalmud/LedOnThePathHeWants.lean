import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10b:5–6. Rabba bar Rav Huna in the name of Rav Huna, or Rav Huna in the name of Rabbi Elazar (alternative attributions; Rabbi Elazar is the Amora ben Pedat): from the Torah, the Prophets and the Writings. For Balaam the first answer was “you shall not go”; when he asked again he was told “go with them”. The number counts his requests and the flag is the first answer. -/
namespace Talmud.LedOnThePathHeWants
open Catalog

def paragraph5 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "אמר", "רב", "הונא", "ואמרי", "לה", "אמר", "רב", "הונא", "א\"ר", "אלעזר", "מן", "התורה", "ומן", "הנביאים", "ומן", "הכתובים", "בדרך", "שאדם", "רוצה", "לילך", "בה", "מוליכין", "אותו"]
def paragraph6 : List String := ["מן", "התורה", "דכתיב", "(במדבר", "כב,", "יב)", "לא", "תלך", "עמהם", "וכתיב", "(במדבר", "כב,", "כ)", "קום", "לך", "אתם", "מן", "הנביאים", "דכתיב", "(ישעיהו", "מח,", "יז)", "אני", "ה'", "אלהיך", "מלמדך", "להועיל", "מדריכך", "בדרך", "(זו)", "תלך", "מן", "הכתובים", "דכתיב", "(משלי", "ג,", "לד)", "אם", "ללצים", "הוא", "יליץ", "ולענוים", "יתן", "חן"]

def words : List String := paragraph5 ++ paragraph6
abbrev sources : List String := ["Torah", "Prophets", "Writings"]
abbrev allowed (request : Nat) (firstAnswer : Bool) : Bool := firstAnswer || decide (request ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 1 = ["אלעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph6.drop 19).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 6 = ["מן", "התורה", "ומן", "הנביאים", "ומן", "הכתובים"]) ∧
    (sources.length = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 3 = ["קום", "לך", "אתם"]) ∧
    (allowed 1 false = false ∧ allowed 2 false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LedOnThePathHeWants
