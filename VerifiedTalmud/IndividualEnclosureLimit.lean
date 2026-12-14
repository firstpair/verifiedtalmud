import VerifiedTalmud.Catalog
/-! 16b:21–23. Measure the enclosed area in units of the area for sowing one seah. The limit is two. The flags record vertical and horizontal elements. The rule is cited in the name of Rabbi Yose son of Rabbi Yehuda. -/
namespace Talmud.IndividualEnclosureLimit
open Catalog

def paragraph21 : List String := ["מקיפין", "בקנים", "וכו':", "בשירא", "אין", "ביחיד", "לא", "והתניא", "ר'", "יהודה", "אומר", "כל", "מחיצות", "שבת", "לא", "התירו", "ליחיד", "יותר", "מבית", "סאתים"]
def paragraph22 : List String := ["כדאמר", "רב", "נחמן", "ואיתימא", "רב", "ביבי", "בר", "אביי", "לא", "נצרכא", "אלא", "ליתן", "להן", "כל", "צרכן", "ה\"נ", "ליתן", "להן", "כל", "צרכן"]
def paragraph23 : List String := ["היכא", "איתמר", "דרב", "נחמן", "ואיתימא", "רב", "ביבי", "בר", "אביי", "אהא", "דתנן", "כל", "מחיצה", "שאינה", "של", "שתי", "וערב", "אינה", "מחיצה", "דברי", "ר'", "יוסי", "בר'", "יהודה"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev valid (warp woof : Bool) := warp && woof

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["יהודה", "אומר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 3 = ["כדאמר", "רב", "נחמן"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 25).take 3 = ["ביבי", "בר", "אביי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 61).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (x : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 14).take 6 = ["לא", "התירו", "ליחיד", "יותר", "מבית", "סאתים"]) ∧
    (x ≤ 2 → x < 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 51).take 8 = ["כל", "מחיצה", "שאינה", "של", "שתי", "וערב", "אינה", "מחיצה"]) ∧
    (valid a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IndividualEnclosureLimit
