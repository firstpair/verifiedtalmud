import VerifiedTalmud.Catalog
/-! 3a:6–8. The flags mark a public domain and the comparison to a sota, who is pure when the doubt arose in a public domain. Plain Rabbi Shimon in this Tannaitic dispute is taken to be Rabbi Shimon bar Yoḥai. The flags mark a husband’s warning and her seclusion. There the matter has grounds, so she is deemed impure; the ritual bath has no such grounds. -/
namespace Talmud.MikvehLikeSota
open Catalog

def paragraph6 : List String := ["ורבי", "שמעון", "סבר", "כי", "סוטה", "מה", "סוטה", "ברה\"ר", "טהור", "הכא", "נמי", "ברה\"ר", "טהור"]
def paragraph7 : List String := ["אי", "מסוטה", "אימא", "כי", "סוטה", "מה", "סוטה", "ברה\"י", "טמאה", "ודאי", "הכא", "נמי", "ברה\"י", "טמאה", "ודאי"]
def paragraph8 : List String := ["הכי", "השתא", "התם", "יש", "רגלים", "לדבר", "שהרי", "קינא", "לה", "ונסתרה", "הכא", "מאי", "רגלים", "לדבר", "איכא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev pureInPublic (publicDomain likeSota : Bool) := publicDomain && likeSota
abbrev certainImpure (warned secluded : Bool) := warned && secluded

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["ורבי", "שמעון", "סבר", "כי", "סוטה"]) ∧
    (pureInPublic true true = true ∧ pureInPublic false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 8 = ["התם", "יש", "רגלים", "לדבר", "שהרי", "קינא", "לה", "ונסתרה"]) ∧
    (certainImpure true true = true ∧ certainImpure w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MikvehLikeSota
