import VerifiedTalmud.Catalog
/-! 57b:6–7. The first flag says she sensed the flow in her flesh, the second that the blood was found in a gestational sac or a piece of tissue. The Gemara derives from “in her flesh” that she must sense it in her flesh. The Hebrew names no speaker; the English attributes the reading to Shmuel. Both conclusions are drawn: she must sense it in her flesh, and blood within a sac or tissue does not count. -/
namespace Talmud.InHerFleshAndNotInASac
open Catalog

def paragraph6 : List String := ["האי", "בבשרה", "מיבעי", "ליה", "שמטמאה", "בפנים", "כבחוץ", "א\"כ", "לימא", "קרא", "בבשר", "מאי", "בבשרה", "שמע", "מינה", "עד", "שתרגיש", "בבשרה"]
def paragraph7 : List String := ["ואכתי", "מיבעי", "ליה", "בבשרה", "ולא", "בשפיר", "ולא", "בחתיכה", "תרתי", "שמע", "מינה"]

def words : List String := paragraph6 ++ paragraph7
abbrev impureBySight (sensedInFlesh inSacOrTissue : Bool) : Bool := sensedInFlesh && !inSacOrTissue

theorem textualCase  :
    ((words.drop 13).take 5 = ["שמע", "מינה", "עד", "שתרגיש", "בבשרה"]) ∧
    (impureBySight false false = false ∧ impureBySight true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 21).take 8 = ["בבשרה", "ולא", "בשפיר", "ולא", "בחתיכה", "תרתי", "שמע", "מינה"]) ∧
    (impureBySight a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.InHerFleshAndNotInASac
