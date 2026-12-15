import VerifiedTalmud.Catalog
/-! 19b:1–2. The flags mark that the ḥalitza was with a widow certainly bound to him and that the rival is certainly bound. With the betrothed widow only doubtfully bound, her ḥalitza does not free a certainly bound rival. Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai, as in the Mishna. The flags mark that the third brother found her permitted and that she was never forbidden to him for a moment. Rabbi Shimon lets him take or release whichever he wishes only with both; Rabbi Meir (ר״מ) exempts both. -/
namespace Talmud.RabbiShimonOnTheLeviratePair
open Catalog

def paragraph1 : List String := ["ר'", "שמעון", "אומר", "ביאתה", "או", "חליצתה", "של", "אחת", "מהם", "פוטרת", "צרתה", "חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרה", "כנסה", "ומת", "ואח\"כ", "נולד", "לו", "אח", "או", "שנולד", "לו", "אח", "ואח\"כ", "כנסה", "ומת", "שתיהן", "פטורות", "מן", "החליצה", "ומן", "הייבום"]
def paragraph2 : List String := ["כנסה", "ונולד", "לו", "אח", "ואח\"כ", "מת", "שתיהן", "פטורות", "מן", "החליצה", "ומן", "הייבום", "דברי", "ר\"מ", "ור'", "שמעון", "אומר", "הואיל", "ובא", "ומצאה", "בהיתר", "ולא", "עמדה", "עליו", "שעה", "אחת", "באיסור", "מייבם", "לאיזו", "מהן", "שירצה", "או", "חולץ", "לאיזו", "מהן", "שירצה"]

def words : List String := paragraph1 ++ paragraph2
abbrev rivalFreed (halitzaWithCertain rivalCertain : Bool) : Bool := halitzaWithCertain || !rivalCertain
abbrev choosesEither (foundPermitted neverForbidden : Bool) : Bool := foundPermitted && neverForbidden

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  if p = «rabbi-meir» then decide ((words.drop 49).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 6 = ["חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרה"]) ∧
    (rivalFreed h r = false ↔ h = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (p n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 53).take 10 = ["הואיל", "ובא", "ומצאה", "בהיתר", "ולא", "עמדה", "עליו", "שעה", "אחת", "באיסור"]) ∧
    (choosesEither p n = true ↔ p = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

end Talmud.RabbiShimonOnTheLeviratePair
