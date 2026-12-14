import VerifiedTalmud.Catalog
/-! 3b:19–21. Rabbi Shimon says it is not; the Rabbis say it is and view the middle rows as absent. The first flag marks Rabbi Shimon’s view, the second dense planting. All cubits are of six handbreadths, some generous and some tight. -/
namespace Talmud.DenseVineyardAndSixHandbreadthCubits
open Catalog

def paragraph19 : List String := ["והא", "איכא", "רצופים", "בארבע", "אמות", "דלקולא", "דתנן", "כרם", "הנטוע", "על", "פחות", "מארבע", "אמות", "רבי", "שמעון", "אומר", "אינו", "כרם", "וחכמים", "אומרים", "כרם", "ורואין", "את", "האמצעיים", "כאילו", "אינם"]
def paragraph20 : List String := ["כרבנן", "דאמרי", "הוי", "כרם", "ואיבעי'", "אימא", "לעולם", "ר'", "שמעון", "ורוב", "אמות", "קאמר"]
def paragraph21 : List String := ["ורבא", "משמיה", "דר\"נ", "אמר", "כל", "אמות", "באמה", "בת", "ששה", "אלא", "הללו", "שוחקות", "והללו", "עצבות"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev isVineyard (shimonView dense : Bool) := !(shimonView && dense)
abbrev handbreadths (cubits : Nat) := cubits * 6

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 3 = ["רבי", "שמעון", "אומר"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["ורבא", "משמיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["רבי", "שמעון", "אומר", "אינו", "כרם", "וחכמים", "אומרים", "כרם"]) ∧
    (isVineyard true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 5 = ["כל", "אמות", "באמה", "בת", "ששה"]) ∧
    (handbreadths c = 6 * c) := by
  refine ⟨by decide, ?_⟩
  unfold handbreadths
  omega

end Talmud.DenseVineyardAndSixHandbreadthCubits
