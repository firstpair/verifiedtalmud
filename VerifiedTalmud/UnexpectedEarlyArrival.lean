import VerifiedTalmud.Catalog
/-! 12b:1. The king singles out an unusually early arrival. Treat habit as a binary attribute. Actual early arrival is required even for someone who usually rises later. -/
namespace Talmud.UnexpectedEarlyArrival
open Catalog

def words : List String := ["את", "הארץ", "למה", "לי", "להקדים", "שמים", "לארץ", "והארץ", "היתה", "תהו", "ובהו", "מכדי", "בשמים", "אתחיל", "ברישא", "מאי", "שנא", "דקא", "חשיב", "מעשה", "ארץ", "תנא", "דבי", "ר'", "ישמעאל", "משל", "למלך", "בשר", "ודם", "שאמר", "לעבדיו", "השכימו", "לפתחי", "השכים", "ומצא", "נשים", "ואנשים", "למי", "משבח", "למי", "שאין", "דרכו", "להשכים", "והשכים"]

abbrev praise (habit early : Bool) := !habit && early

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 23).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 37).take 7 = ["למי", "משבח", "למי", "שאין", "דרכו", "להשכים", "והשכים"]) ∧
    (praise h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 39).take 5 = ["למי", "שאין", "דרכו", "להשכים", "והשכים"]) ∧
    (praise h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.UnexpectedEarlyArrival
