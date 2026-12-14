import VerifiedTalmud.Catalog
/-! 48b:18. The first flag grants the northern requirement for the burnt offering. The second grants that a fixed time makes the paschal offering stricter. Both premises are needed. The teaching then rejects the conclusion from a verse, which this model does not encode. -/
namespace Talmud.PaschalNorthInference
open Catalog

def words : List String := ["דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "יכול", "יהא", "פסח", "טעון", "צפון", "ודין", "הוא", "ומה", "עולה", "שכן", "לא", "קבע", "לו", "זמן", "לשחיטתו", "קבע", "לו", "צפון", "פסח", "שקבע", "לו", "זמן", "לשחיטתו", "אינו", "דין", "שיקבע", "לו", "צפון", "ת\"ל", "אותו"]

abbrev afortiori (baseRule stricter : Bool) := baseRule && stricter

theorem textualCase (s : Bool) :
    ((words.drop 14).take 10 = ["עולה", "שכן", "לא", "קבע", "לו", "זמן", "לשחיטתו", "קבע", "לו", "צפון"]) ∧
    (afortiori true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 24).take 10 = ["פסח", "שקבע", "לו", "זמן", "לשחיטתו", "אינו", "דין", "שיקבע", "לו", "צפון"]) ∧
    (afortiori a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PaschalNorthInference
