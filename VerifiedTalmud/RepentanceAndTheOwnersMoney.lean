import VerifiedTalmud.Catalog
/-! 19a:6. Fix the scholar and the next day in the teaching of Rabbi Yishmael’s school. Model the presumption of repentance. Restored means that return to the owner has been observed. The test governs the observer’s inference. -/
namespace Talmud.RepentanceAndTheOwnersMoney
open Catalog

def words : List String := ["תנא", "דבי", "ר'", "ישמעאל", "אם", "ראית", "תלמיד", "חכם", "שעבר", "עבירה", "בלילה", "אל", "תהרהר", "אחריו", "ביום", "שמא", "עשה", "תשובה", "שמא", "סלקא", "דעתך", "אלא", "ודאי", "עשה", "תשובה", "והני", "מילי", "בדברים", "שבגופו", "אבל", "בממונא", "עד", "דמהדר", "למריה:"]

abbrev presume (financial restored : Bool) := !financial || restored

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 4 = ["אל", "תהרהר", "אחריו", "ביום"] ∧
     (words.drop 21).take 4 = ["אלא", "ודאי", "עשה", "תשובה"]) ∧
    (presume false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 5 = ["אבל", "בממונא", "עד", "דמהדר", "למריה:"]) ∧
    (presume true r ≠ presume false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepentanceAndTheOwnersMoney
