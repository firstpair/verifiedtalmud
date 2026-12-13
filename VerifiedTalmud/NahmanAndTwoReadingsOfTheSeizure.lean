import VerifiedTalmud.Catalog
/-! 116b:17–18. Compare each position in the two normalized words. The second letter alone distinguishes them. The two statements explicitly defend both readings. Collect the two readings each time they appear. The arguments proceed in reverse order, forming a four-word palindrome after intervening material is excluded. -/
namespace Talmud.NahmanAndTwoReadingsOfTheSeizure
open Catalog

def paragraph17 : List String := ["גמ׳", "אמר", "רב", "נחמן", "בר", "יצחק", "מאן", "דתני", "מסיקין", "לא", "משתבש", "ומאן", "דתני", "מציקין", "לא", "משתבש", "מאן", "דתני", "מציקין", "לא", "משתבש", "דכתיב", "(דברים", "כח,", "נג)", "במצור", "ובמצוק"]
def paragraph18 : List String := ["ומאן", "דתני", "מסיקין", "לא", "משתבש", "דכתיב", "(דברים", "כח,", "מב)", "יירש", "הצלצל", "ומתרגמינן", "יחסניניה", "סקאה:"]

def words : List String := paragraph17 ++ paragraph18
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def forms := [(words.drop 8).take 1, (words.drop 13).take 1]
def namesOfReaders := forms.map (fun x => letters (x.headD ""))

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 3 = ["מסיקין", "לא", "משתבש"] ∧
     (words.drop 13).take 3 = ["מציקין", "לא", "משתבש"] ∧
     (words.drop 25).take 2 = ["במצור", "ובמצוק"]) ∧
    (let a := namesOfReaders.headD []; let b := namesOfReaders.getLast?.getD []; a.length = 6 ∧ b.length = 6 ∧ ((List.range 6).filter fun i => a[i]? != b[i]?) = [1]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 5 = ["מאן", "דתני", "מציקין", "לא", "משתבש"] ∧
     (words.drop 27).take 5 = ["ומאן", "דתני", "מסיקין", "לא", "משתבש"] ∧
     (words.drop 38).take 3 = ["ומתרגמינן", "יחסניניה", "סקאה:"]) ∧
    (let l := (words.map letters).filter (fun x => namesOfReaders.contains x); l = namesOfReaders ++ namesOfReaders.reverse ∧ l = l.reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanAndTwoReadingsOfTheSeizure
