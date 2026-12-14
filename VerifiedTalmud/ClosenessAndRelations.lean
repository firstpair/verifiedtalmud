import VerifiedTalmud.Catalog
/-! 13a:9–10. Code a prohibition limited to forbidden relations as one and a prohibition of any closeness as two. Ulla’s statement forbids any closeness, which the Gemara notes is at odds with his practice of kissing his sisters. -/
namespace Talmud.ClosenessAndRelations
open Catalog

def paragraph9 : List String := ["ופליגא", "דר'", "פדת", "דאמר", "ר'", "פדת", "לא", "אסרה", "תורה", "אלא", "קורבה", "של", "גלוי", "עריות", "בלבד", "שנאמר", "(ויקרא", "יח,", "ו)", "איש", "איש", "אל", "כל", "שאר", "בשרו", "לא", "תקרבו", "לגלות", "ערוה"]
def paragraph10 : List String := ["עולא", "כי", "הוי", "אתי", "מבי", "רב", "הוה", "מנשק", "להו", "לאחוותיה", "אבי", "חדייהו", "ואמרי", "לה", "אבי", "ידייהו", "ופליגא", "דידיה", "אדידיה", "דאמר", "עולא", "אפי'", "שום", "קורבה", "אסור", "משום", "לך", "לך", "אמרי", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב:"]

def words : List String := paragraph9 ++ paragraph10
abbrev scope (p : Person) : Nat := if p = «rabbi-pedat» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pedat» then decide ((words.drop 5).take 4 = ["פדת", "לא", "אסרה", "תורה"]) else
  if p = «ulla» then decide ((words.drop 29).take 4 = ["עולא", "כי", "הוי", "אתי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 9 = ["לא", "אסרה", "תורה", "אלא", "קורבה", "של", "גלוי", "עריות", "בלבד"]) ∧
    (scope «rabbi-pedat» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 51).take 8 = ["שום", "קורבה", "אסור", "משום", "לך", "לך", "אמרי", "נזירא"]) ∧
    (scope «ulla» = 2 ∧ scope «rabbi-pedat» < scope «ulla») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClosenessAndRelations
