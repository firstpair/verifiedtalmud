import VerifiedTalmud.Catalog
/-! 2a:1–4. Four: the first of Nisan, the first of Elul (for animal tithe; Rabbi Elazar and Rabbi Shimon say the first of Tishrei), the first of Tishrei and Shevat. ר"ש is taken to be Rabbi Shimon bar Yoḥai; Rabbi Elazar is left unnamed. Beit Shammai say the first, Beit Hillel the fifteenth. -/
namespace Talmud.FourNewYears
open Catalog

def paragraph1 : List String := ["מתני׳", "ארבעה", "ראשי", "שנים", "הם", "באחד", "בניסן", "ר\"ה", "למלכים", "ולרגלים"]
def paragraph2 : List String := ["באחד", "באלול", "ראש", "השנה", "למעשר", "בהמה", "ר'", "אלעזר", "ור\"ש", "אומרים", "באחד", "בתשרי"]
def paragraph3 : List String := ["באחד", "בתשרי", "ראש", "השנה", "לשנים", "ולשמיטין", "וליובלות", "לנטיעה", "ולירקות"]
def paragraph4 : List String := ["באחד", "בשבט", "ראש", "השנה", "לאילן", "כדברי", "בית", "שמאי", "בית", "הלל", "אומרים", "בחמשה", "עשר", "בו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev newYears : List String := ["first of Nisan", "first of Elul", "first of Tishrei", "first of Shevat"]
abbrev treeNewYearDay (hillel : Bool) : Nat := if hillel then 15 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["ור\"ש", "אומרים"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["ארבעה", "ראשי", "שנים", "הם"]) ∧
    (newYears.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 5 = ["בית", "הלל", "אומרים", "בחמשה", "עשר"]) ∧
    (treeNewYearDay false = 1 ∧ treeNewYearDay true = 15) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourNewYears
