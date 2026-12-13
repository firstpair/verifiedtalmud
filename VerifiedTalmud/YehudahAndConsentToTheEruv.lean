import VerifiedTalmud.Catalog
/-! 81b:1–2. Under Rabbi Yehudah’s distinction the presence of consent eliminates the difference between the two categories. Its absence separates the courtyard case from the boundary case. Compare the two eruv decisions with a rule permitting consent or unqualified benefit. Agreement for both consent values forces the classification of the eruv as beneficial to coincide with its classification as a courtyard eruv. -/
namespace Talmud.YehudahAndConsentToTheEruv
open Catalog

def paragraph1 : List String := ["ומודים", "בשאר", "כל", "האדם", "שזכו", "לו", "מעותיו", "שאין", "מערבין", "לאדם", "אלא", "מדעתו"]
def paragraph2 : List String := ["אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "בעירובי", "תחומין", "אבל", "בעירובי", "חצירות", "מערבין", "לדעתו", "ושלא", "לדעתו", "לפי", "שזכין", "לאדם", "שלא", "בפניו", "ואין", "חבין", "לאדם", "שלא", "בפניו:"]

def words : List String := paragraph1 ++ paragraph2
def allow (courtyard consent : Bool) := consent || courtyard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 5 = ["שאין", "מערבין", "לאדם", "אלא", "מדעתו"] ∧
     (words.drop 20).take 7 = ["אבל", "בעירובי", "חצירות", "מערבין", "לדעתו", "ושלא", "לדעתו"]) ∧
    (allow true c ≠ allow false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 9 = ["שזכין", "לאדם", "שלא", "בפניו", "ואין", "חבין", "לאדם", "שלא", "בפניו:"] ∧
     (words.drop 18).take 2 = ["בעירובי", "תחומין"]) ∧
    ((allow k true = (true || b) ∧ allow k false = (false || b)) ↔ k = b) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

end Talmud.YehudahAndConsentToTheEruv
