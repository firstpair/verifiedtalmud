import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 108a:8–9. The first identifies rivers and springs as a substitute for rain. Rabbi Yosei invokes the resemblance of the eye to water. Compare the two explanations at the level of the material of the flood. -/
namespace Talmud.WaterInTwoAccountsOfPride
open Catalog

def paragraph8 : List String := ["והיא", "גרמה", "שאמרו", "לאל", "(איוב", "כא,", "יד)", "סור", "ממנו", "ודעת", "דרכיך", "לא", "חפצנו", "מה", "שדי", "כי", "נעבדנו", "ומה", "נועיל", "כי", "נפגע", "בו", "אמרו", "כלום", "צריכין", "אנו", "לו", "אלא", "לטיפה", "של", "גשמים", "יש", "לנו", "נהרות", "ומעינות", "שאנו", "מסתפקין", "מהן", "אמר", "הקב\"ה", "בטובה", "שהשפעתי", "להן", "בה", "מכעיסין", "אותי", "ובה", "אני", "דן", "אותם", "שנאמר", "(בראשית", "ו,", "יז)", "ואני", "הנני", "מביא", "את", "המבול", "מים"]
def paragraph9 : List String := ["ר'", "יוסי", "אמר", "דור", "המבול", "לא", "נתגאו", "אלא", "בשביל", "גלגל", "העין", "שדומה", "למים", "[שנאמר", "(בראשית", "ו,", "ב)", "ויקחו", "להם", "נשים", "מכל", "אשר", "בחרו]", "לפיכך", "דן", "אותן", "במים", "שדומה", "לגלגל", "העין", "שנאמר", "(בראשית", "ז,", "יא)", "נבקעו", "כל", "מעינות", "תהום", "רבה", "וארבות", "השמים", "נפתחו"]

def words : List String := paragraph8 ++ paragraph9
inductive Motif where | supply | resemblance deriving DecidableEq
abbrev link (yosei : Bool) : Motif := if yosei then .resemblance else .supply
abbrev medium : Motif → String
  | .supply => "מים"
  | .resemblance => "מים"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 61).take 1 = ["יוסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph8.drop 4).take 1 = ["(איוב"]) else
  false

theorem textualCase (y : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 31).take 7 = ["יש", "לנו", "נהרות", "ומעינות", "שאנו", "מסתפקין", "מהן"] ∧
     (words.drop 69).take 4 = ["גלגל", "העין", "שדומה", "למים"]) ∧
    (link y = .supply ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 54).take 6 = ["ואני", "הנני", "מביא", "את", "המבול", "מים"] ∧
     (words.drop 83).take 4 = ["לפיכך", "דן", "אותן", "במים"]) ∧
    (link y ≠ link (!y) ∧ medium (link y) = medium (link (!y)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WaterInTwoAccountsOfPride
