import VerifiedTalmud.Catalog
/-! 113a:1–2. The first entry tracks availability of a meal offering in the two settings under discussion. The remaining entries concern intent beyond the time, leftovers and eating while impure. All three remain in force for offerings subject to them. -/
namespace Talmud.PrivateAltarsAndTheThreeSharedRestrictions
open Catalog

def paragraph1 : List String := ["ומתן", "סביב", "ותנופה", "והגשה", "ר\"י", "אומר", "אין", "מנחה", "בבמה", "וכיהון", "ובגדי", "שרת", "וכלי", "שרת", "וריח", "ניחוח", "ומחיצה", "לדמים", "וריחוץ", "ידים", "ורגלים"]
def paragraph2 : List String := ["אבל", "הזמן", "הנותר", "והטמא", "שוין", "בזה", "ובזה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev altar122 (privateSite : Bool) := (!privateSite,[true,true,true])

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 1 = ["ר\"י"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["ר\"י", "אומר", "אין", "מנחה", "בבמה"]) ∧
    ((altar122 true).1 = false ∧ (altar122 false).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 7 = ["אבל", "הזמן", "הנותר", "והטמא", "שוין", "בזה", "ובזה:"]) ∧
    ((altar122 p).2 = (altar122 (!p)).2 ∧ (altar122 p).2.count true = 3) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PrivateAltarsAndTheThreeSharedRestrictions
