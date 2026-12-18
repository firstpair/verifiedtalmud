import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 76a:7–8. A barley grain is used; iron inflames the wound. The son is Rabba bar Rav Huna and the father is Rav Huna, whose statement about women follows. -/
namespace Talmud.NeitherSonNorFather
open Catalog

def paragraph7 : List String := ["שלח", "ליה", "רב", "אידי", "בר", "אבין", "לאביי", "היכי", "עבדינן", "מייתינן", "שערתא", "ומסרטינן", "ליה", "ומייתינן", "תרבא", "ושייפינן", "ומייתינן", "שומשנא", "גמלא", "ומנכתינן", "ליה", "ופסקינן", "ליה", "לרישיה", "ודוקא", "שערתא", "אבל", "פרזלא", "מזרף", "זריף", "וה\"מ", "קטן", "אבל", "גדול", "מיקפולי", "מיקפל"]
def paragraph8 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "המטיל", "מים", "משתי", "מקומות", "פסול", "אמר", "רבא", "לית", "הלכתא", "לא", "כברא", "ולא", "כאבא", "ברא", "הא", "דאמרן", "אבא", "דא\"ר", "הונא", "נשים", "המסוללות", "זו", "בזו", "פסולות", "לכהונה"]

def words : List String := paragraph7 ++ paragraph8
abbrev properScratch (barleyGrain iron : Bool) := barleyGrain && !iron
abbrev setAside (son father p : Person) : Bool := if p = son ∨ p = father then true else false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["לאביי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 37).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 46).take 3 = ["אמר", "רבא", "לית"]) else
  if p = «rav-huna» then decide ((words.drop 59).take 2 = ["הונא", "נשים"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((paragraph7.drop 2).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem textualCase (b i : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 24).take 6 = ["ודוקא", "שערתא", "אבל", "פרזלא", "מזרף", "זריף"]) ∧
    (properScratch b i = true ↔ b = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

theorem consequence  :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 48).take 6 = ["לית", "הלכתא", "לא", "כברא", "ולא", "כאבא"]) ∧
    (setAside «rabbah-b-rav-huna» «rav-huna» «rabbah-b-rav-huna» = true ∧ setAside «rabbah-b-rav-huna» «rav-huna» «rav-huna» = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherSonNorFather
