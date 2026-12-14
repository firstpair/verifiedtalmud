import VerifiedTalmud.Catalog
/-! 15a:1–2. The first Tanna counts one violation; Sumkhos in Rabbi Meir’s name counts two, and each violation carries forty lashes. Rava suggests that Rabbi Yoḥanan ben Nuri counts separately only where the relatives bear distinct names. The flag records distinct names. -/
namespace Talmud.FortyOrEightyForTheGranddaughter
open Catalog

def paragraph1 : List String := ["שחטה", "ואת", "בת", "בתה", "ואח\"כ", "שחט", "את", "בתה", "סופג", "את", "הארבעים", "סומכוס", "אומר", "משום", "רבי", "מאיר", "סופג", "שמונים"]
def paragraph2 : List String := ["אמר", "רבא", "דלמא", "לא", "היא", "עד", "כאן", "לא", "קאמר", "ר'", "יוחנן", "בן", "נורי", "הכא", "אלא", "משום", "שמות", "מוחלקין", "דמיקריא", "חמותו", "ומיקריא", "אם", "חמותו", "ומיקריא", "אם", "חמיו"]

def words : List String := paragraph1 ++ paragraph2
abbrev violations (distinctNames : Bool) : Nat := if distinctNames then 2 else 1
abbrev lashes (count : Nat) : Nat := 40 * count

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 11).take 5 = ["סומכוס", "אומר", "משום", "רבי", "מאיר"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 4 = ["משום", "רבי", "מאיר", "סופג"]) else
  if p = «rava» then decide ((words.drop 18).take 3 = ["אמר", "רבא", "דלמא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 26).take 5 = ["קאמר", "ר'", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 8).take 10 = ["סופג", "את", "הארבעים", "סומכוס", "אומר", "משום", "רבי", "מאיר", "סופג", "שמונים"]) ∧
    (lashes 1 = 40 ∧ lashes 2 = 80) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 32).take 4 = ["אלא", "משום", "שמות", "מוחלקין"]) ∧
    (lashes (violations d) = 80 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FortyOrEightyForTheGranddaughter
