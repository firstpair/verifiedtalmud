import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 51b:6–7. A true first flag marks unspecified dill. A true second flag selects the first wording of Rav Ḥisda’s answer. The two wordings differ only about unspecified dill. -/
namespace Talmud.DillMadeForRelish
open Catalog

def paragraph6 : List String := ["אמר", "רב", "חסדא", "כי", "תניא", "ההיא", "בשבת", "העשויה", "לכמך"]
def paragraph7 : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתי'", "קמיה", "דרב", "כהנא", "(אמר)", "לא", "תימא", "בשבת", "העשויה", "לכמך", "הא", "סתמא", "לקדרה", "אלא", "סתם", "שבת", "לכמך", "עשויה", "דתנן", "השבת", "משנתנה", "טעם", "בקדרה", "אין", "בה", "משום", "תרומה", "ואינה", "מטמאה", "טומאת", "אוכלין"]

def words : List String := paragraph6 ++ paragraph7
abbrev forRelish (unspecified hisda : Bool) := !unspecified || !hisda

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 1 = ["אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph7.drop 6).take 2 = ["דרב", "כהנא"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 13 = ["לא", "תימא", "בשבת", "העשויה", "לכמך", "הא", "סתמא", "לקדרה", "אלא", "סתם", "שבת", "לכמך", "עשויה"]) ∧
    (forRelish true h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["כי", "תניא", "ההיא", "בשבת", "העשויה", "לכמך"]) ∧
    (forRelish false h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DillMadeForRelish
