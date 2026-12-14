import VerifiedTalmud.Catalog
/-! 62b:15–16. Count the weakened strength and the dimmed eyesight once each. Read the figure as four hundreds. -/
namespace Talmud.GenealogyBookHidden
open Catalog

def paragraph15 : List String := ["אמר", "רמי", "בר", "רב", "יודא", "א\"ר", "מיום", "שנגנז", "ספר", "יוחסין", "תשש", "כחן", "של", "חכמי'", "וכהה", "מאור", "עיניהם"]
def paragraph16 : List String := ["אמר", "מר", "זוטרא", "(דברי", "הימים", "א", "ח,", "לח)", "בין", "אצל", "לאצל", "טעינו", "ד'", "מאה", "גמלי", "דדרשא"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rami-b-rav-yud» then decide ((words.drop 1).take 4 = ["רמי", "בר", "רב", "יודא"]) else
  if p = «mar-zutra» then decide ((words.drop 18).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rami-b-rav-yud» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 6).take 11 = ["מיום", "שנגנז", "ספר", "יוחסין", "תשש", "כחן", "של", "חכמי'", "וכהה", "מאור", "עיניהם"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h n : Nat) :
    (inPassage «rami-b-rav-yud» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 25).take 8 = ["בין", "אצל", "לאצל", "טעינו", "ד'", "מאה", "גמלי", "דדרשא"]) ∧
    (h = 100 → n = 4*h → n = 400) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GenealogyBookHidden
