import VerifiedTalmud.Catalog
/-! 6b:15–16. Rav Mattana derives Rabbi Shimon’s reason from the verse. Counting three uses is an assumption of the model. Two full walls and the one of a handbreadth, which Rav places opposite the end. -/
namespace Talmud.HandbreadthWallPlacement
open Catalog

def paragraph15 : List String := ["רב", "מתנה", "אמר", "טעמיה", "דר\"ש", "מהכא", "(ישעיהו", "ד,", "ו)", "וסוכה", "תהיה", "לצל", "יומם", "מחורב", "ולמחסה", "ולמסתור", "מזרם", "וממטר"]
def paragraph16 : List String := ["ואותו", "טפח", "היכן", "מעמידו", "אמר", "רב", "מעמידו", "כנגד", "היוצא"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 0).take 2 = ["רב", "מתנה"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["אמר", "רב", "מעמידו"]) else
  false

theorem textualCase (u w : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["לצל", "יומם", "מחורב", "ולמחסה", "ולמסתור"]) ∧
    (u = 3 → w = u + 1 → w = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f t : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["ואותו", "טפח", "היכן", "מעמידו"]) ∧
    (f = 2 → t = 1 → f + t = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HandbreadthWallPlacement
