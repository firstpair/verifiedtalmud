import VerifiedTalmud.Catalog
/-! 35b:13–15. The first flag marks a promise of victory, the second victory in that battle. If the divine name had promised victory and Israel lost, the promise would not be kept, which cannot be. He holds the names sacred: what was promised was kept, because Israel had not asked whether they would win; only at the last, when Pinḥas son of Elazar son of Aaron asked, was victory promised and given. -/
namespace Talmud.GibeahNamesSacredOrProfane
open Catalog

def paragraph13 : List String := ["כל", "שמות", "האמורים", "בגבעת", "בנימין", "ר\"א", "אומר", "חול", "רבי", "יהושע", "אומר", "קדש"]
def paragraph14 : List String := ["אמר", "לו", "ר\"א", "וכי", "מבטיח", "ואינו", "עושה"]
def paragraph15 : List String := ["אמר", "לו", "ר'", "יהושע", "מה", "שהבטיח", "עשה", "והם", "לא", "ביחנו", "אם", "לנצוח", "אם", "לנצח", "באחרונה", "שביחנו", "הסכימו", "על", "ידן", "שנאמר", "(שופטים", "כ,", "כח)", "ופנחס", "בן", "אלעזר", "בן", "אהרן", "(הכהן)", "עומד", "לפניו", "בימים", "ההם", "לאמר", "האוסיף", "עוד", "לצאת", "למלחמה", "עם", "[בני]", "בנימין", "אחי", "אם", "אחדל", "וגו'"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev promiseKept (promisedVictory won : Bool) := !promisedVictory || won

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 3 = ["רבי", "יהושע", "אומר"]) else
  if p = «pinchas» then decide ((words.drop 42).take 1 = ["ופנחס"]) else
  if p = «aaron» then decide ((words.drop 46).take 1 = ["אהרן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «pinchas» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 15).take 4 = ["וכי", "מבטיח", "ואינו", "עושה"]) ∧
    (promiseKept true false = false ∧ promiseKept p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «pinchas» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 23).take 3 = ["מה", "שהבטיח", "עשה"]) ∧
    (promiseKept false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GibeahNamesSacredOrProfane
