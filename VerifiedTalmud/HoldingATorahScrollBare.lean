import VerifiedTalmud.Catalog
/-! 14a:8–9. The first flag records contact with a scroll, the second hands otherwise clean. The reason is Rabbi Parnakh’s report from Rabbi Yoḥanan. Not all his mitzvot, only the merit of that mitzva. -/
namespace Talmud.HoldingATorahScrollBare
open Catalog

def paragraph8 : List String := ["והידים", "מפני", "שהידים", "עסקניות", "הן", "תנא", "אף", "ידים", "הבאות", "מחמת", "ספר", "פוסלות", "את", "התרומה", "משום", "דר'", "פרנך", "דא\"ר", "פרנך", "א\"ר", "יוחנן", "האוחז", "ס\"ת", "ערום", "נקבר", "ערום", "ערום", "ס\"ד", "אלא", "א\"ר", "זירא", "ערום", "בלא", "מצות", "בלא", "מצות", "ס\"ד", "אלא", "אימא", "ערום", "בלא", "אותה", "מצוה"]
def paragraph9 : List String := ["הי", "גזור", "ברישא", "אילימא", "הא", "גזור", "ברישא"]

def words : List String := paragraph8 ++ paragraph9
abbrev disqualifiesTeruma (touchedScroll otherwiseClean : Bool) := touchedScroll || !otherwiseClean
def lost (zeiraCorrection : Bool) : String := if zeiraCorrection then "that mitzva" else "all mitzvot"

def inPassage (p : Person) : Bool :=
  if p = «rebbi-parnakh» then decide ((words.drop 16).take 1 = ["פרנך"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["יוחנן", "האוחז"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 4 = ["זירא", "ערום", "בלא", "מצות"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-parnakh» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 8 = ["אף", "ידים", "הבאות", "מחמת", "ספר", "פוסלות", "את", "התרומה"]) ∧
    (disqualifiesTeruma true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rebbi-parnakh» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 37).take 6 = ["אלא", "אימא", "ערום", "בלא", "אותה", "מצוה"]) ∧
    (lost true = "that mitzva" ∧ lost false = "all mitzvot") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoldingATorahScrollBare
