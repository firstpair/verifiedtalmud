import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:7–9. The flags record reciting learned material and analyzing in depth. The reconciliation assigns his statement to recitation. Joseph’s words to his brothers are assigned to analysis in depth. -/
namespace Talmud.StudyOnTheRoad
open Catalog

def paragraph7 : List String := ["(בראשית", "מה,", "כד)", "אל", "תרגזו", "בדרך", "אמר", "רבי", "אלעזר", "אמר", "להם", "יוסף", "לאחיו", "אל", "תתעסקו", "בדבר", "הלכה", "שמא", "תרגזו", "עליכם", "הדרך"]
def paragraph8 : List String := ["איני", "והאמר", "ר'", "אלעאי", "בר", "ברכיה", "שני", "תלמידי", "חכמים", "שמהלכים", "בדרך", "ואין", "ביניהן", "דברי", "תורה", "ראויין", "לישרף", "שנאמר", "(מלכים", "ב", "ב,", "יא)", "ויהי", "המה", "הולכים", "(הולך)", "ודבר", "והנה", "רכב", "אש", "וסוסי", "אש", "ויפרידו", "בין", "שניהם", "טעמא", "דאיכא", "דיבור", "הא", "ליכא", "דיבור", "ראויין", "לישרף"]
def paragraph9 : List String := ["לא", "קשיא", "הא", "למיגרס", "הא", "לעיוני"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev proper (recite analyze : Bool) := recite && !analyze

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 11).take 1 = ["יוסף"]) else
  if p = «rabbi-ila-b-yeverekhya» then decide ((words.drop 24).take 3 = ["אלעאי", "בר", "ברכיה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-ila-b-yeverekhya» = true ∧
     (words.drop 27).take 11 = ["שני", "תלמידי", "חכמים", "שמהלכים", "בדרך", "ואין", "ביניהן", "דברי", "תורה", "ראויין", "לישרף"] ∧
     (words.drop 66).take 4 = ["הא", "למיגרס", "הא", "לעיוני"]) ∧
    (proper r false = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-ila-b-yeverekhya» = true ∧
     (words.drop 13).take 8 = ["אל", "תתעסקו", "בדבר", "הלכה", "שמא", "תרגזו", "עליכם", "הדרך"]) ∧
    (proper true a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StudyOnTheRoad
