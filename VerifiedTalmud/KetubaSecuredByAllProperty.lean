import VerifiedTalmud.Catalog
/-! 82b:11–13. The flag marks a virgin. A virgin’s contract is two hundred zuz and a widow’s a maneh, one hundred. Stages: 0 the sum kept in her father’s house, 1 kept in her father-in-law’s house, 2 all his property pledged to the contract. Under the first two the husband could still say “take your contract and go”; Shimon ben Shataḥ’s enactment ended that. -/
namespace Talmud.KetubaSecuredByAllProperty
open Catalog

def paragraph11 : List String := ["תניא", "נמי", "הכי", "בראשונה", "היו", "כותבין", "לבתולה", "מאתים", "ולאלמנה", "מנה", "והיו", "מזקינין", "ולא", "היו", "נושאין", "נשים", "התקינו", "שיהיו", "מניחין", "אותה", "בבית", "אביה", "ועדיין", "כשהוא", "כועס", "עליה", "אומר", "לה", "לכי", "אצל", "כתובתיך"]
def paragraph12 : List String := ["התקינו", "שיהיו", "מניחין", "אותה", "בבית", "חמיה", "עשירות", "עושות", "אותה", "קלתות", "של", "כסף", "ושל", "זהב", "עניות", "היו", "עושות", "אותה", "עביט", "של", "מימי", "רגלים"]
def paragraph13 : List String := ["ועדיין", "כשכועס", "עליה", "אומר", "לה", "טלי", "כתובתיך", "וצאי", "עד", "שבא", "שמעון", "בן", "שטח", "ותיקן", "שיהא", "כותב", "לה", "כל", "נכסי", "אחראין", "לכתובתה:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev ketuba (virgin : Bool) : Nat := if virgin then 200 else 100
abbrev easyDivorce (stage : Nat) : Bool := stage != 2
abbrev enacted (p : Person) : Nat := if p = «shimon-b-shetach» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 63).take 3 = ["שמעון", "בן", "שטח"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-shetach» = true ∧
     (words.drop 3).take 7 = ["בראשונה", "היו", "כותבין", "לבתולה", "מאתים", "ולאלמנה", "מנה"]) ∧
    (ketuba true = 200 ∧ ketuba false = 100 ∧ ketuba true = 2 * ketuba false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-shetach» = true ∧
     (words.drop 61).take 6 = ["עד", "שבא", "שמעון", "בן", "שטח", "ותיקן"]) ∧
    (enacted «shimon-b-shetach» = 2 ∧ easyDivorce 0 = true ∧ easyDivorce 1 = true ∧ easyDivorce (enacted «shimon-b-shetach») = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KetubaSecuredByAllProperty
