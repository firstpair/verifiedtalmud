import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:18. Order the two offerings by the stated time constraint. The proposed inference requires preservation of the northern location from the burnt offering to the Paschal offering. Fix the former requirement. Interpret the limiting word as retaining the northern location for the burnt offering alone in this pair. This is exactly the assignment that violates preservation. -/
namespace Talmud.TheTimeAndTheNorth
open Catalog

def words : List String := ["דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "יכול", "יהא", "פסח", "טעון", "צפון", "ודין", "הוא", "ומה", "עולה", "שכן", "לא", "קבע", "לו", "זמן", "לשחיטתו", "קבע", "לו", "צפון", "פסח", "שקבע", "לו", "זמן", "לשחיטתו", "אינו", "דין", "שיקבע", "לו", "צפון", "ת\"ל", "אותו"]


def monotone (burnt paschal : Bool) := !burnt || paschal
def accepted (burnt paschal : Bool) := burnt && !paschal

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-zevachim-48b» then decide ((words.drop 2).take 3 = ["אליעזר", "בן", "יעקב"]) else
  false

theorem requiredPremise (p : Bool) :
    (inPassage «eliezer-ben-yaakov-zevachim-48b» = true ∧
     (words.drop 2).take 9 = ["אליעזר", "בן", "יעקב", "אומר", "יכול", "יהא", "פסח", "טעון", "צפון"] ∧
     (words.drop 14).take 10 = ["עולה", "שכן", "לא", "קבע", "לו", "זמן", "לשחיטתו", "קבע", "לו", "צפון"] ∧
     (words.drop 24).take 10 = ["פסח", "שקבע", "לו", "זמן", "לשחיטתו", "אינו", "דין", "שיקבע", "לו", "צפון"]) ∧
    (monotone true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem theExclusion (b p : Bool) :
    (inPassage «eliezer-ben-yaakov-zevachim-48b» = true ∧
     (words.drop 29).take 7 = ["אינו", "דין", "שיקבע", "לו", "צפון", "ת\"ל", "אותו"]) ∧
    (accepted b p = true ↔ monotone b p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.TheTimeAndTheNorth
