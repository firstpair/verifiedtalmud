import VerifiedTalmud.Catalog
/-! 11b:13. Rabbi Yirmeya reconciles the Mishnah with Rabbi Yoḥanan’s statement. In the case under discussion treat both instructions as the debtor’s authorization. Compare the two authorized acts with seizing on one creditor’s behalf without permission. Hold the other acquisition conditions fixed. -/
namespace Talmud.GiveAsAuthorizationToAcquire
open Catalog

def words : List String := ["כל", "האומר", "תנו", "כאומר", "זכו", "דמי"]

def context11bp12 : List String := ["אדהכי", "איתער", "בהו", "ר'", "ירמיה", "אמר", "להו", "דרדקי", "הכי", "א\"ר", "יוחנן", "התופס", "לבעל", "חוב", "במקום", "שחב", "לאחרים", "לא", "קנה", "וא\"ת", "משנתינו"]
inductive Act where
  | seize | give | acquire
  deriving DecidableEq
def effective (a : Act) (hurts : Bool) := a != .seize || !hurts
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context11bp12.drop 3).take 2 = ["ר'", "ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context11bp12.drop 9).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (harms : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["כל", "האומר", "תנו", "כאומר", "זכו", "דמי"]) ∧
    (((context11bp12.drop 11).take 8 = ["התופס", "לבעל", "חוב", "במקום", "שחב", "לאחרים", "לא", "קנה"]) ∧ (effective .give harms = effective .acquire harms ∧ effective .give harms = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases harms <;> decide

theorem consequence (a : Act) (harms : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["תנו", "כאומר", "זכו", "דמי"]) ∧
    (((context11bp12.drop 11).take 8 = ["התופס", "לבעל", "חוב", "במקום", "שחב", "לאחרים", "לא", "קנה"]) ∧ (effective a harms ≠ effective .give harms ↔ a = .seize ∧ harms = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases harms <;> decide

end Talmud.GiveAsAuthorizationToAcquire
