import VerifiedTalmud.Catalog
/-! 95b:1–2. Rabbi Eliezer: “send out every leper, zav and corpse-impure” links them. The first flag marks a time when the corpse-impure are sent out, the second a zav. Then neither are zavim and lepers. -/
namespace Talmud.ZavimInTheCourtyardAtAnImpurePassover
open Catalog

def paragraph1 : List String := ["רבי", "אליעזר", "אומר", "יכול", "דחקו", "זבין", "ומצורעין", "ונכנסו", "לעזרה", "בפסח", "הבא", "בטומאה", "יכול", "יהו", "חייבין", "תלמוד", "לומר", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "וכל", "זב", "וכל", "טמא", "לנפש", "בשעה", "שטמאי", "מתים", "משתלחין", "זבין", "ומצורעין", "משתלחין"]
def paragraph2 : List String := ["אין", "טמאי", "מתים", "משתלחין", "אין", "זבין", "ומצורעין", "משתלחין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (corpseImpureSent isZav : Bool) := corpseImpureSent && isZav

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 7 = ["בשעה", "שטמאי", "מתים", "משתלחין", "זבין", "ומצורעין", "משתלחין"]) ∧
    (liable true true = true ∧ liable false z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 7 = ["אין", "טמאי", "מתים", "משתלחין", "אין", "זבין", "ומצורעין"]) ∧
    (liable false z = false ∧ liable true z = z) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.ZavimInTheCourtyardAtAnImpurePassover
