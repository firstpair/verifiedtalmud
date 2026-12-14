import VerifiedTalmud.Catalog
/-! 95b:13–15. Count a house, a child and a wife as one each. Three occurrences establish it and two do not. The plain Rabbi Elazar who comments on the baraita is taken as Rabbi Elazar ben Pedat. Rav Huna’s question to Rav about strung meat follows. -/
namespace Talmud.SignsNotDivination
open Catalog

def paragraph13 : List String := ["תניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "בית", "תינוק", "ואשה", "אף", "על", "פי", "שאין", "נחש", "יש", "סימן"]
def paragraph14 : List String := ["אמר", "ר'", "אלעזר", "והוא", "דאיתחזק", "תלתא", "זימני", "דכתיב", "(בראשית", "מב,", "לו)", "יוסף", "איננו", "ושמעון", "איננו", "ואת", "בנימין", "תקחו"]
def paragraph15 : List String := ["בעא", "מיניה", "רב", "הונא", "מרב", "בחרוזין", "מהו", "א\"ל", "אל", "תהי", "שוטה", "בחרוזין", "הרי", "זה", "סימן", "איכא", "דאמרי", "אמר", "רב", "הונא", "אמר", "רב", "בחרוזין", "הרי", "זה", "סימן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev established (times : Nat) : Bool := decide (3 ≤ times)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 18).take 3 = ["אלעזר", "והוא", "דאיתחזק"]) else
  if p = «rav-huna» then decide ((words.drop 36).take 3 = ["רב", "הונא", "מרב"]) else
  if p = «rav» then decide ((words.drop 54).take 3 = ["אמר", "רב", "בחרוזין"]) else
  false

theorem textualCase (house child wife : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 10 = ["בית", "תינוק", "ואשה", "אף", "על", "פי", "שאין", "נחש", "יש", "סימן"]) ∧
    (house = 1 → child = 1 → wife = 1 → house + child + wife = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 4 = ["והוא", "דאיתחזק", "תלתא", "זימני"]) ∧
    (established 3 = true ∧ established 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsNotDivination
