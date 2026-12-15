import VerifiedTalmud.Catalog
/-! 117b:15. Fix the loss by flooding. Read the unqualified Elazar in the baraita as the tanna ben Shamua. The Sages allow pointing to the existing parcel. Test the adequacy of the existing parcel alone, with no substitute offered. -/
namespace Talmud.TheFloodedFieldAndTheDutyToReplace
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "הגוזל", "שדה", "מחבירו", "ושטפה", "נהר", "חייב", "להעמיד", "לו", "שדה", "אחר", "דברי", "ר'", "אלעזר", "וחכ\"א", "אומר", "לו", "הרי", "שלך", "לפניך"]

inductive Remedy where | otherField | existingField deriving DecidableEq
abbrev remedy (elazar : Bool) := if elazar then Remedy.otherField else Remedy.existingField

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 14).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 7).take 5 = ["חייב", "להעמיד", "לו", "שדה", "אחר"] ∧
     (words.drop 15).take 6 = ["וחכ\"א", "אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (remedy true = .otherField ∧ remedy false = .existingField) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 2).take 5 = ["הגוזל", "שדה", "מחבירו", "ושטפה", "נהר"] ∧
     (words.drop 18).take 3 = ["הרי", "שלך", "לפניך"]) ∧
    (remedy e = .existingField ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheFloodedFieldAndTheDutyToReplace
