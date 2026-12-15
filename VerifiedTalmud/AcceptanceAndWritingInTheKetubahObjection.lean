import VerifiedTalmud.Catalog
/-! 132b:1–2. For the stated distribution, acceptance suffices on this reading even if the husband did not write her a grant. Take the first tanna’s position as the inference proposed in the objection. Only acceptance without writing separates the readings. -/
namespace Talmud.AcceptanceAndWritingInTheKetubahObjection
open Catalog

def paragraph1 : List String := ["ומקולי", "כתובה", "שנו", "כאן"]
def paragraph2 : List String := ["תנן", "ר'", "יוסי", "אומר", "אם", "קבלה", "עליה", "אע\"פ", "שלא", "כתב", "לה", "אבדה", "כתובתה", "מכלל", "דת\"ק", "סבר", "כתיבה", "וקבלה", "בעי"]

def words : List String := paragraph1 ++ paragraph2
abbrev loses74 (yose accepts written : Bool) := accepts && (yose || written)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 1 = ["יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 11 = ["יוסי", "אומר", "אם", "קבלה", "עליה", "אע\"פ", "שלא", "כתב", "לה", "אבדה", "כתובתה"]) ∧
    (loses74 true a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 6 = ["מכלל", "דת\"ק", "סבר", "כתיבה", "וקבלה", "בעי"]) ∧
    ((loses74 true a w ≠ loses74 false a w) ↔ a = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

end Talmud.AcceptanceAndWritingInTheKetubahObjection
