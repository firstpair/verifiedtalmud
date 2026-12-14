import VerifiedTalmud.Catalog
/-! 26b:2–4. The flags mark following the tree rather than the ground, a consecrated tree, and consecrated ground. Roots of an ordinary tree in consecrated ground carry no liability for misuse if the roots follow the tree. The questioner, Yaakov of Hadeyyav, is not in the catalog. If the roots followed the ground, using the roots in consecrated ground would be misuse. -/
namespace Talmud.RootsOfAnOrdinaryTreeInConsecratedLand
open Catalog

def paragraph2 : List String := ["היה", "חופר", "בור", "שיח", "ומערה", "קוצץ", "ויורד", "והעצים", "שלו", "(וכו'):", "בעא", "מיניה", "יעקב", "הדייבא", "מרב", "חסדא", "עצים", "של", "מי"]
def paragraph3 : List String := ["אמר", "ליה", "תניתוה", "שרשי", "אילן", "של", "הדיוט", "הבאין", "בשל", "הקדש", "לא", "נהנין", "ולא", "מועלין"]
def paragraph4 : List String := ["אי", "אמרת", "בשלמא", "בתר", "אילן", "אזלינן", "משום", "הכי", "לא", "מועלין", "אלא", "אי", "אמרת", "בתר", "קרקע", "אזלינן", "אמאי", "לא", "מועלין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev misuse (followTree treeConsecrated landConsecrated : Bool) := if followTree then treeConsecrated else landConsecrated

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 14).take 3 = ["מרב", "חסדא", "עצים"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 22).take 11 = ["שרשי", "אילן", "של", "הדיוט", "הבאין", "בשל", "הקדש", "לא", "נהנין", "ולא", "מועלין"]) ∧
    (misuse true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 43).take 9 = ["אלא", "אי", "אמרת", "בתר", "קרקע", "אזלינן", "אמאי", "לא", "מועלין"]) ∧
    (misuse false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RootsOfAnOrdinaryTreeInConsecratedLand
