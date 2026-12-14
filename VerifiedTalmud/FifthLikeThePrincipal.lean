import VerifiedTalmud.Catalog
/-! 54a:15–18. One each for consecrated property, teruma and second tithe. The verse makes the fifth like the principal, so what cannot redeem or repay the principal cannot do so for the fifth. -/
namespace Talmud.FifthLikeThePrincipal
open Catalog

def paragraph15 : List String := ["אמר", "רמי", "בר", "חמא", "הרי", "אמרו", "הקדש", "אינו", "מתחלל", "על", "הקרקע", "דרחמנא", "אמר", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו", "חומשו", "מהו", "שיתחלל", "על", "הקרקע"]
def paragraph16 : List String := ["תרומה", "אינה", "משתלמת", "אלא", "מן", "החולין", "דרחמנא", "אמר", "(ויקרא", "כב,", "יד)", "ונתן", "לכהן", "את", "הקדש", "דבר", "הראוי", "להיות", "קדש", "חומשה", "מהו", "שישתלם", "שלא", "מן", "החולין"]
def paragraph17 : List String := ["מעשר", "אין", "מתחלל", "על", "האסימון", "דרחמנא", "אמר", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "בידך", "לרבות", "כל", "דבר", "שיש", "עליו", "צורה", "חומשו", "מהו", "שיתחלל", "על", "האסימון"]
def paragraph18 : List String := ["אתגלגל", "מלתא", "ומטא", "לקמיה", "דרבא", "אמר", "להו", "אמר", "קרא", "עליו", "לרבות", "חומשו", "כמותו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev fifthValid (principalValid sameRule : Bool) := if sameRule then principalValid else true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 77).take 2 = ["לקמיה", "דרבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["חומשו", "מהו", "שיתחלל", "על", "הקרקע"] ∧
     (words.drop 44).take 6 = ["חומשה", "מהו", "שישתלם", "שלא", "מן", "החולין"] ∧
     (words.drop 69).take 5 = ["חומשו", "מהו", "שיתחלל", "על", "האסימון"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 83).take 4 = ["עליו", "לרבות", "חומשו", "כמותו"]) ∧
    (fifthValid p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FifthLikeThePrincipal
