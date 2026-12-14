import VerifiedTalmud.Catalog
/-! 81a:4–5. The first flag marks a slaughter fit for its purpose, the second Rabbi Shimon’s view; slaughter of sacrificial animals outside is unfit. Penalties are ranked 0 none, 1 a prohibition without karet, 2 karet. Rava cites this baraita against Rav Hamnuna’s report. -/
namespace Talmud.SlaughterThatIsNotFit
open Catalog

def paragraph4 : List String := ["אמר", "רב", "המנונא", "אומר", "היה", "רבי", "שמעון", "אין", "אותו", "ואת", "בנו", "נוהג", "בקדשים", "מאי", "טעמא", "כיון", "דאמר", "רבי", "שמעון", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "שחיטת", "קדשים", "נמי", "שחיטה", "שאינה", "ראויה", "היא"]
def paragraph5 : List String := ["מתיב", "רבא", "אותו", "ואת", "בנו", "קדשים", "בחוץ", "ר'", "שמעון", "אומר", "שני", "בלא", "תעשה", "שהיה", "רבי", "שמעון", "אומר", "כל", "הראוי", "לבא", "לאחר", "זמן", "הרי", "הוא", "בלא", "תעשה", "ואין", "בו", "כרת", "וחכמים", "אומרים", "כל", "שאין", "בו", "כרת", "אינו", "בלא", "תעשה"]

def words : List String := paragraph4 ++ paragraph5
abbrev countsAsSlaughter (fitForPurpose shimonView : Bool) := fitForPurpose || !shimonView
def penalty (shimonView fitLater : Bool) : Nat := if fitLater then (if shimonView then 1 else 0) else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-(ii)» then decide ((words.drop 0).take 3 = ["אמר", "רב", "המנונא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 4 = ["אומר", "היה", "רבי", "שמעון"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-hamnuna-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]) ∧
    (countsAsSlaughter f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-hamnuna-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 12 = ["כל", "הראוי", "לבא", "לאחר", "זמן", "הרי", "הוא", "בלא", "תעשה", "ואין", "בו", "כרת"]) ∧
    (penalty true true = 1 ∧ penalty false true = 0 ∧ penalty true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterThatIsNotFit
