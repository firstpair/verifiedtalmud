import VerifiedTalmud.Catalog
/-! 45b:1. “Six and six” on his hands and on his feet: six on each of four limbs, twenty-four in all. The first flag marks reading the verse as praise, the second extra digits. Both sides read one verse: one reads it as praise and finds the priest fit, the other as disgrace. Rabbi Yitzḥak is the Amora of that name. -/
namespace Talmud.SixFingersAndSixToes
open Catalog

def words : List String := ["יתר", "בידיו", "וברגליו:", "אמר", "ר'", "יצחק", "ושניהם", "מקרא", "אחד", "דרשו", "(שמואל", "ב", "כא,", "טו)", "ותהי", "עוד", "מלחמה", "וכתי'", "(שמואל", "ב", "כא,", "כ)", "ויהי", "איש", "מדון", "אצבע", "ידיו", "ואצבע", "רגליו", "שש", "ושש", "מר", "סבר", "בגנותיה", "משתעי", "ומר", "סבר", "בשבחיה", "משתעי"]

abbrev totalDigits (perLimb : Nat) : Nat := 4 * perLimb
abbrev fitForService (readAsPraise extraDigits : Bool) : Bool := !extraDigits || readAsPraise

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 4).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 27).take 4 = ["ואצבע", "רגליו", "שש", "ושש"]) ∧
    (n = totalDigits 6 → n = 24) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (r : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 31).take 8 = ["מר", "סבר", "בגנותיה", "משתעי", "ומר", "סבר", "בשבחיה", "משתעי"]) ∧
    (fitForService r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SixFingersAndSixToes
