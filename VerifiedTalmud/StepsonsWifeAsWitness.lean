import VerifiedTalmud.Catalog
/-! 28b:1–3. In Sura the answer is that a husband is like his wife, so the stepson’s wife is like a daughter-in-law. There the answer is that a wife is like her husband, proved from the uncle’s wife who is called an aunt. The printed text brackets a name after “Rav” in Rav Huna’s chain, so only Rav Huna is linked. -/
namespace Talmud.StepsonsWifeAsWitness
open Catalog

def paragraph1 : List String := ["גוילי", "בעו", "מיניה", "מהו", "שיעיד", "אדם", "באשת", "חורגו"]
def paragraph2 : List String := ["בסורא", "אמרי", "בעל", "כאשתו"]
def paragraph3 : List String := ["בפומבדיתא", "אמרי", "אשה", "כבעלה", "דאמר", "רב", "הונא", "אמר", "רב", "(נחמן)", "מניין", "שהאשה", "כבעלה", "דכתיב", "(ויקרא", "יח,", "יד)", "ערות", "אחי", "אביך", "לא", "תגלה", "אל", "אשתו", "לא", "תקרב", "דודתך", "היא", "והלא", "אשת", "דודו", "היא", "מכלל", "דאשה", "כבעלה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayTestify (husbandLikeWife wifeLikeHusband : Bool) := !(husbandLikeWife || wifeLikeHusband)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 17).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 5 = ["מהו", "שיעיד", "אדם", "באשת", "חורגו"] ∧
     (words.drop 8).take 4 = ["בסורא", "אמרי", "בעל", "כאשתו"]) ∧
    (mayTestify true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 12).take 4 = ["בפומבדיתא", "אמרי", "אשה", "כבעלה"] ∧
     (words.drop 40).take 6 = ["והלא", "אשת", "דודו", "היא", "מכלל", "דאשה"]) ∧
    (mayTestify h true = false ∧ mayTestify false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StepsonsWifeAsWitness
