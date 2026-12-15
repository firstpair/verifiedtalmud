import VerifiedTalmud.Catalog
/-! 29b:12–13. “There” in “Miriam died there” is compared to “there” of the heifer whose neck is broken. The first flag is the verbal analogy, the second that the heifer is forbidden for benefit; the corpse is forbidden only if both hold. Atonement is written of it as of offerings, which are forbidden for benefit. The first flag says atonement is written, the second that the term is read as for offerings. -/
namespace Talmud.MiriamsDeathAndTheHeifer
open Catalog

def paragraph12 : List String := ["ומת", "גופיה", "מנלן", "אתיא", "שם", "שם", "מעגלה", "ערופה", "כתיב", "הכא", "(במדבר", "כ,", "א)", "ותמת", "שם", "מרים", "וכתיב", "התם", "(דברים", "כא,", "ד)", "וערפו", "שם", "את", "העגלה", "בנחל", "מה", "להלן", "אסור", "בהנאה", "אף", "כאן", "נמי", "אסור", "בהנאה"]
def paragraph13 : List String := ["והתם", "מנלן", "אמרי", "דבי", "רבי", "ינאי", "כפרה", "כתיב", "בה", "כקדשים:"]

def words : List String := paragraph12 ++ paragraph13
abbrev corpseForbidden (gezeraShava heiferForbidden : Bool) : Bool := gezeraShava && heiferForbidden
abbrev heiferForbidden (atonementWritten likeOfferings : Bool) : Bool := atonementWritten && likeOfferings

def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((words.drop 13).take 3 = ["ותמת", "שם", "מרים"]) else
  if p = «rabbi-yannai» then decide ((words.drop 38).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «miriam» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 26).take 9 = ["מה", "להלן", "אסור", "בהנאה", "אף", "כאן", "נמי", "אסור", "בהנאה"]) ∧
    (corpseForbidden true true = true ∧ corpseForbidden g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «miriam» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 41).take 3 = ["כפרה", "כתיב", "בה"]) ∧
    (heiferForbidden true true = true ∧ heiferForbidden a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MiriamsDeathAndTheHeifer
