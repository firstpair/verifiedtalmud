import VerifiedTalmud.Catalog
/-! 38b:15. Use Samlai’s all-priest case. Count those in the original gathering who do not ascend. Zeira identifies brethren in the fields. Assume a nonempty group there and count it separately from the original gathering. -/
namespace Talmud.TheCongregationConsistingEntirelyOfPriests
open Catalog

def words : List String := ["אמר", "אדא", "א\"ר", "שמלאי", "בית", "הכנסת", "שכולה", "כהנים", "כולן", "עולין", "לדוכן", "למי", "מברכין", "אמר", "ר'", "זירא", "לאחיהם", "שבשדות"]

abbrev remaining (priests others : Nat) := priests + others - priests
inductive Audience where | inside | fields deriving DecidableEq
abbrev recipients := Audience.fields

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 3).take 1 = ["שמלאי"]) else
  if p = «rav-zera» then decide ((words.drop 15).take 1 = ["זירא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 7 = ["בית", "הכנסת", "שכולה", "כהנים", "כולן", "עולין", "לדוכן"]) ∧
    (remaining p 0 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold remaining; omega

theorem consequence (f p : Nat) :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 11).take 2 = ["למי", "מברכין"] ∧
     (words.drop 16).take 2 = ["לאחיהם", "שבשדות"]) ∧
    (0 < f → recipients = .fields ∧ remaining p 0 < f) := by
  refine ⟨by decide, ?_⟩
  simp [recipients, remaining]

end Talmud.TheCongregationConsistingEntirelyOfPriests
