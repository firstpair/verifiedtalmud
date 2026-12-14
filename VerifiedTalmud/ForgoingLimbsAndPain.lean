import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93a:7–9. The first flag marks injury to a limb, the second that the victim waived payment; no one truly waives his limbs. A baraita exempts one told “strike me, wound me, on condition you are exempt”, though people do not forgo pain either; Rava was silent. -/
namespace Talmud.ForgoingLimbsAndPain
open Catalog

def paragraph7 : List String := ["האומר", "סמא", "את", "עיני", "כו':", "א\"ל", "רב", "אסי", "בר", "חמא", "לרבא", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph8 : List String := ["אמר", "ליה", "רישא", "לפי", "שאין", "אדם", "מוחל", "על", "ראשי", "אברים"]
def paragraph9 : List String := ["א\"ל", "וכי", "אדם", "מוחל", "על", "צערו", "דתניא", "הכני", "פצעני", "על", "מנת", "לפטור", "פטור", "אישתיק"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev exempt (limb waived : Bool) : Bool := waived && !limb

def inPassage (p : Person) : Bool :=
  if p = «rav-assi-b-hama» then decide ((words.drop 6).take 4 = ["רב", "אסי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["שאין", "אדם", "מוחל", "על", "ראשי", "אברים"]) ∧
    (exempt true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-assi-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 6 = ["הכני", "פצעני", "על", "מנת", "לפטור", "פטור"]) ∧
    (exempt false true = true ∧ exempt false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgoingLimbsAndPain
