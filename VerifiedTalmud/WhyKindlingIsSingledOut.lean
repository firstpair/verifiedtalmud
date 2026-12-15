import VerifiedTalmud.Catalog
/-! 6b:4–5. Compare only the two replies to the question attributed to Rabbi Yishmael’s school. The false flag selects Rabbi Yosei’s ordinary prohibition and the true flag Rabbi Natan’s division of liability. -/
namespace Talmud.WhyKindlingIsSingledOut
open Catalog

def paragraph4 : List String := ["אלא", "סד\"א", "תיתי", "מהבערה", "דתנא", "דבי", "רבי", "ישמעאל", "(שמות", "לה,", "ג)", "לא", "תבערו", "אש", "בכל", "מושבותיכם", "מה", "ת\"ל"]
def paragraph5 : List String := ["מה", "ת\"ל", "אי", "לרבי", "יוסי", "ללאו", "אי", "לר'", "נתן", "לחלק"]

def words : List String := paragraph4 ++ paragraph5
inductive Purpose where | ordinaryProhibition | separateLiability deriving DecidableEq
abbrev reading (natan : Bool) := if natan then Purpose.separateLiability else .ordinaryProhibition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["לרבי", "יוסי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 25).take 2 = ["לר'", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 4 = ["דתנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 11).take 7 = ["לא", "תבערו", "אש", "בכל", "מושבותיכם", "מה", "ת\"ל"]) ∧
    (reading false ≠ reading true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 20).take 8 = ["אי", "לרבי", "יוסי", "ללאו", "אי", "לר'", "נתן", "לחלק"]) ∧
    (reading n = .separateLiability ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhyKindlingIsSingledOut
