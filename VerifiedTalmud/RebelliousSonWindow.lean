import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:7–8. The second flag marks one fit to be called a father. Rav Dimi reports the reading from the West. Count whole months. The limit of three is written as a numeral letter in Rabbi Kruspedai’s statement. -/
namespace Talmud.RebelliousSonWindow
open Catalog

def paragraph7 : List String := ["לא", "לעולם", "דאיעבר", "בתר", "דאייתי", "שתי", "שערות", "ואוליד", "בתר", "דאקיף", "זקן", "ודקא", "קשיא", "דרבי", "כרוספדאי", "כי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "בן", "ולא", "הראוי", "לקרותו", "אב"]
def paragraph8 : List String := ["גופא", "אמר", "ר'", "כרוספדאי", "א\"ר", "שבתי", "כל", "ימיו", "של", "בן", "סורר", "ומורה", "אינן", "אלא", "ג'", "חדשים", "בלבד", "והאנן", "תנן", "משיביא", "שתי", "שערות", "ועד", "שיקיף", "זקן", "הקיף", "זקן", "אע\"ג", "דלא", "מלו", "ג'", "חדשים", "מלו", "ג'", "חדשים", "אע\"ג", "דלא", "הקיף"]

def words : List String := paragraph7 ++ paragraph8
abbrev liable (son fitFather : Bool) := son && !fitFather
def window (m : Nat) := m ≤ 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-kruspedai» then decide ((words.drop 14).take 1 = ["כרוספדאי"]) else
  if p = «rav-dimi» then decide ((words.drop 18).take 1 = ["דימי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shabbetai» then decide ((paragraph8.drop 4).take 2 = ["א\"ר", "שבתי"]) else
  false

theorem textualCase (s f : Bool) :
    (participant «rabbi-shabbetai» = true) ∧
    ((inPassage «rabbi-kruspedai» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 22).take 5 = ["בן", "ולא", "הראוי", "לקרותו", "אב"]) ∧
    (liable s f = true ↔ s = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (m : Nat) :
    (participant «rabbi-shabbetai» = true) ∧
    ((inPassage «rabbi-kruspedai» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 33).take 8 = ["כל", "ימיו", "של", "בן", "סורר", "ומורה", "אינן", "אלא"]) ∧
    (window m → window (m+1) ∨ m = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold window
  omega

end Talmud.RebelliousSonWindow
