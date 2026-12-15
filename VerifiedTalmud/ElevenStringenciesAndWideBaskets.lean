import VerifiedTalmud.Catalog
/-! 22a:2–4. Number the eleven from one and compare with ordinary food prepared under sacred purity standards. Assume no narrow mouth in this basket class. Vary the remaining interposition concern. -/
namespace Talmud.ElevenStringenciesAndWideBaskets
open Catalog

def paragraph2 : List String := ["סבר", "לה", "כהא", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "י\"א", "מעלות", "שנו", "כאן", "שש", "ראשונות", "בין", "לקודש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקודש", "אחרונות", "לקודש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקודש"]
def paragraph3 : List String := ["מאי", "איכא", "בין", "דרבא", "לדר'", "אילא"]
def paragraph4 : List String := ["איכא", "בינייהו", "סל", "וגרגותני", "שמילאן", "כלים", "והטבילן", "למ\"ד", "משום", "חציצה", "איכא", "למ\"ד", "משום", "גזירה", "שמא", "יטביל", "מחטין", "וצינוריות", "בכלי", "שאין", "בפיו", "כשפופרת", "הנוד", "סל", "וגרגותני", "שאין", "בפיהן", "כשפופרת", "הנוד", "ליכא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev applies (sacred : Bool) (i : Nat) := 1 ≤ i ∧ i ≤ 11 ∧ (sacred = true ∨ i ≤ 6)
abbrev blocks (rava narrow interposed : Bool) := if rava then narrow else interposed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 6).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["דרבא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 36).take 2 = ["לדר'", "אילא"]) else
  false

theorem textualCase (i : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 0).take 9 = ["סבר", "לה", "כהא", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה"] ∧
     (words.drop 13).take 10 = ["שש", "ראשונות", "בין", "לקודש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקודש"] ∧
     (words.drop 23).take 9 = ["אחרונות", "לקודש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקודש"]) ∧
    ((applies true i ∧ ¬ applies false i) ↔ 7 ≤ i ∧ i ≤ 11) := by
  refine ⟨by decide, ?_⟩
  simp [applies] <;> omega

theorem consequence (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 32).take 6 = ["מאי", "איכא", "בין", "דרבא", "לדר'", "אילא"] ∧
     (words.drop 38).take 4 = ["איכא", "בינייהו", "סל", "וגרגותני"] ∧
     (words.drop 45).take 4 = ["למ\"ד", "משום", "חציצה", "איכא"]) ∧
    (blocks true false i ≠ blocks false false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ElevenStringenciesAndWideBaskets
