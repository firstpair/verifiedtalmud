import VerifiedTalmud.Catalog
/-! 139a:19–21. View 1 is that statement: a valuation cannot be vowed without the words upon me, so they impose no responsibility. View 2 is Rava’s objection. Its author, written as Rav Hamnuna, is not identified among his namesakes. One can vow a valuation without the words upon me, so under view 2 saying them does create responsibility; he goes on to cite Rabbi Natan’s baraita. -/
namespace Talmud.ValuationWithoutUponMe
open Catalog

def paragraph19 : List String := ["אמר", "רב", "המנונא", "הכל", "מודים", "בערכין", "אע\"ג", "דאמר", "עלי", "לא", "מיחייב", "מאי", "טעמא", "דלא", "מיתמר", "ליה", "בלא", "עלי"]
def paragraph20 : List String := ["היכי", "לימא", "לימא", "ערכי", "אמאן", "לימא", "ערך", "פלוני", "אמאן"]
def paragraph21 : List String := ["מתקיף", "לה", "רבא", "לימא", "הריני", "בערכי", "הריני", "בערך", "פלוני", "ועוד", "תניא", "רבי", "נתן", "אומר", "(ויקרא", "כז,", "כג)", "ונתן", "את", "הערכך", "ביום", "ההוא", "קדש", "לה'", "מה", "תלמוד", "לומר", "לפי", "שמצינו", "בהקדשות", "ומעשרות", "שמתחללין", "על", "מעות", "שבחולין", "נגנבו", "או", "שאבדו", "אינן", "חייבין", "באחריותן"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev liableForLoss (view : Nat) (saidUponMe isValuation : Bool) := saidUponMe && (decide (view = 2) || !isValuation)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 29).take 1 = ["רבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 38).take 2 = ["רבי", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 3).take 3 = ["הכל", "מודים", "בערכין"]) ∧
    (liableForLoss 1 true true = false ∧ liableForLoss 1 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 30).take 6 = ["לימא", "הריני", "בערכי", "הריני", "בערך", "פלוני"]) ∧
    (liableForLoss 2 true true = true ∧ liableForLoss 2 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValuationWithoutUponMe
