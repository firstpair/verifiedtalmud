import VerifiedTalmud.Catalog
/-! 32b:7. Use zero-based word positions in the reported blessing and the response to Melchizedek. Prepending any common number of words to the passage preserves the order Abraham challenges. -/
namespace Talmud.AbrahamBlessingOrder
open Catalog

def words : List String := ["שנאמר", "ויברכהו", "ויאמר", "ברוך", "אברם", "לאל", "עליון", "קונה", "שמים", "וארץ", "וברוך", "אל", "עליון", "(בראשית", "יד", "יט-כ)", "אמר", "לו", "אברהם", "וכי", "מקדימין", "ברכת", "עבד", "לברכת", "קונו", "מיד", "נתנה", "לאברהם", "שנאמר", "נאם", "ה'", "לאדני", "שב", "לימיני", "עד", "אשית", "אויביך", "הדום", "לרגליך", "(תהלים", "קי,", "א)", "ובתריה", "כתיב", "נשבע", "ה'", "ולא", "ינחם", "אתה", "כהן", "לעולם", "על", "דברתי", "מלכי", "צדק", "(תהלים", "קי,", "ד)", "על", "דיבורו", "של", "מלכי", "צדק"]

def servant : Nat := 3
def creator : Nat := 10
def objection : Nat := 16

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 18).take 1 = ["אברהם"]) else
  if p = «melchizedek» then decide ((words.drop 53).take 1 = ["מלכי"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «melchizedek» = true ∧
     (words.drop 3).take 2 = ["ברוך", "אברם"] ∧
     (words.drop 10).take 3 = ["וברוך", "אל", "עליון"] ∧
     (words.drop 16).take 3 = ["אמר", "לו", "אברהם"]) ∧
    (servant < creator ∧ creator < objection) := by
  refine ⟨by decide, ?_⟩
  unfold servant creator objection
  decide

theorem consequence (n : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «melchizedek» = true ∧
     (words.drop 19).take 6 = ["וכי", "מקדימין", "ברכת", "עבד", "לברכת", "קונו"] ∧
     (words.drop 58).take 5 = ["על", "דיבורו", "של", "מלכי", "צדק"]) ∧
    (n + servant < n + creator) := by
  refine ⟨by decide, ?_⟩
  unfold servant creator
  omega

end Talmud.AbrahamBlessingOrder
