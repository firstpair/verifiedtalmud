import VerifiedTalmud.Catalog
/-! 75a:5–7. Model the contrast between a disqualification in either line of offspring and one extending to both sons and daughters. The two tests disagree precisely when the status differs by sex. Once daughters are eligible, the stricter requirement that all offspring be disqualified cannot be met. The other rule separates the two readings precisely when sons are disqualified. -/
namespace Talmud.UllaAndTheDaughtersOfConverts
open Catalog

def paragraph5 : List String := ["רשב\"ג", "אומר", "כל", "שאתה", "נושא", "בתו", "אתה", "נושא", "אלמנתו", "וכל", "שאי", "אתה", "נושא", "את", "בתו", "אי", "אתה", "נושא", "אלמנתו", "מאי", "איכא", "בין", "ר'", "יוסי", "לרשב\"ג", "אמר", "עולא", "גר", "עמוני", "ומואבי", "איכא", "בינייהו", "ושניהם", "לא", "למדוה", "אלא", "מכהן", "גדול", "באלמנה"]
def paragraph6 : List String := ["דר'", "יוסי", "סבר", "כי", "כ\"ג", "באלמנה", "מה", "כהן", "גדול", "באלמנה", "שזרעו", "פסול", "ופוסל", "אף", "כל", "שזרעו", "פסול", "פוסל"]
def paragraph7 : List String := ["ורשב\"ג", "ככהן", "גדול", "באלמנה", "מה", "כ\"ג", "באלמנה", "שכל", "זרעו", "פסול", "אף", "כל", "שכל", "זרעו", "פסול", "אפילו", "נקבות", "לאפוקי", "גר", "עמוני", "ומואבי", "דנקבות", "הוו", "כשרות", "לבא", "בקהל", "דאמר", "מר", "עמוני", "ולא", "עמונית", "מואבי", "ולא", "מואבית"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def eitherLine (m f : Bool) := m || f
def allLines (m f : Bool) := m && f

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 2 = ["ר'", "יוסי"]) else
  if p = «ulla» then decide ((words.drop 26).take 1 = ["עולא"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 25).take 7 = ["אמר", "עולא", "גר", "עמוני", "ומואבי", "איכא", "בינייהו"] ∧
     (words.drop 69).take 5 = ["שכל", "זרעו", "פסול", "אפילו", "נקבות"]) ∧
    (eitherLine m f ≠ allLines m f ↔ m ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (sons : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 74).take 9 = ["לאפוקי", "גר", "עמוני", "ומואבי", "דנקבות", "הוו", "כשרות", "לבא", "בקהל"] ∧
     (words.drop 85).take 6 = ["עמוני", "ולא", "עמונית", "מואבי", "ולא", "מואבית"]) ∧
    ((allLines sons false = false) ∧ (eitherLine sons false ≠ allLines sons false ↔ sons = true)) := by
  refine ⟨by decide, ?_⟩
  cases sons <;> decide

end Talmud.UllaAndTheDaughtersOfConverts
