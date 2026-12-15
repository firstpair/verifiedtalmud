import VerifiedTalmud.Catalog
/-! 18b:12. The first flag marks that he intended to purify them, the second that he washed for non-sacred food. The first baraita makes his hands pure only with intent; Rav Nahman resolves the contradiction by setting the other baraita in non-sacred food, so the first is read as speaking of food that needs more care. The flags are as before. Rav Nahman says the second baraita speaks of non-sacred food, for which intention is not required. -/
namespace Talmud.WashingHandsWithIntent
open Catalog

def words : List String := ["ת\"ר", "הנוטל", "ידיו", "נתכוון", "ידיו", "טהורות", "לא", "נתכוון", "ידיו", "טמאות", "וכן", "המטביל", "ידיו", "נתכוון", "ידיו", "טהורות", "לא", "נתכוון", "ידיו", "טמאות", "והתניא", "בין", "נתכוון", "בין", "לא", "נתכוון", "ידיו", "טהורות", "אמר", "רב", "נחמן", "לא", "קשיא", "כאן", "לחולין"]

abbrev handsPure (intended forNonSacred : Bool) := intended || forNonSacred

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 28).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 7 = ["נתכוון", "ידיו", "טהורות", "לא", "נתכוון", "ידיו", "טמאות"]) ∧
    (handsPure true s = true ∧ handsPure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 7 = ["בין", "נתכוון", "בין", "לא", "נתכוון", "ידיו", "טהורות"]) ∧
    (handsPure i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WashingHandsWithIntent
