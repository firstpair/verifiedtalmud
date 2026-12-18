import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 96b:19–20. The word “in the wilderness” appears in both passages. If it is true he reveals what the Torah concealed; if not he slanders a righteous man. -/
namespace Talmud.WoodGathererIdentified
open Catalog

def paragraph19 : List String := ["ת\"ר", "מקושש", "זה", "צלפחד", "וכן", "הוא", "אומר", "(במדבר", "טו,", "לב)", "ויהיו", "בני", "ישראל", "במדבר", "וימצאו", "איש", "וגו'", "ולהלן", "הוא", "אומר", "(במדבר", "כז,", "ג)", "אבינו", "מת", "במדבר", "מה", "להלן", "צלפחד", "אף", "כאן", "צלפחד", "דברי", "ר'", "עקיבא"]
def paragraph20 : List String := ["אמר", "לו", "ר'", "יהודה", "בן", "בתירא", "עקיבא", "בין", "כך", "ובין", "כך", "אתה", "עתיד", "ליתן", "את", "הדין", "אם", "כדבריך", "התורה", "כיסתו", "ואתה", "מגלה", "אותו", "ואם", "לאו", "אתה", "מוציא", "לעז", "על", "אותו", "צדיק"]

def words : List String := paragraph19 ++ paragraph20
abbrev sameMan (wordHere wordThere : Bool) := wordHere && wordThere
abbrev charges (identificationTrue taught : Bool) : Nat := if taught then (if identificationTrue then 1 else 2) else 0

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 1).take 3 = ["מקושש", "זה", "צלפחד"]) else
  if p = «rabbi-akiva» then decide ((words.drop 41).take 5 = ["עקיבא", "בין", "כך", "ובין", "כך"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((paragraph20.drop 2).take 4 = ["ר'", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «zelophehad» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 6 = ["מה", "להלן", "צלפחד", "אף", "כאן", "צלפחד"]) ∧
    (sameMan a b = true ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «zelophehad» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 42).take 9 = ["בין", "כך", "ובין", "כך", "אתה", "עתיד", "ליתן", "את", "הדין"]) ∧
    (charges t true ≠ 0 ∧ charges t false = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WoodGathererIdentified
