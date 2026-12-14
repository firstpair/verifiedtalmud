import VerifiedTalmud.Catalog
/-! 88b:3–5. The first flag marks that the master said a kid, the second that the animal in question is the kid. The slave slaughters both and stipulates: the animal his master named is the master’s, and the other is his own. The first flag marks that the slave forgot, the second that the master forgot. When both forgot, neither animal is known to be registered for anyone, so both go to be burned (and the participants are exempt from the second Pesaḥ). -/
namespace Talmud.SlaveWhoForgotWhichAnimal
open Catalog

def paragraph3 : List String := ["מתני׳", "האומר", "לעבדו", "צא", "ושחוט", "עלי", "את", "הפסח", "שחט", "גדי", "יאכל", "שחט", "טלה", "יאכל", "שחט", "גדי", "וטלה", "יאכל", "מן", "הראשון"]
def paragraph4 : List String := ["שכח", "מה", "אמר", "לו", "רבו", "כיצד", "יעשה", "ישחט", "טלה", "וגדי", "ויאמר", "אם", "גדי", "אמר", "לי", "רבי", "גדי", "שלו", "וטלה", "שלי", "ואם", "טלה", "אמר", "לי", "רבי", "הטלה", "שלו", "וגדי", "שלי"]
def paragraph5 : List String := ["שכח", "רבו", "מה", "אמר", "לו", "שניהן", "יצאו", "לבית", "השריפה", "ופטורין", "מלעשות", "פסח", "שני:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mastersAnimal (masterSaidKid slaughteredKid : Bool) := masterSaidKid == slaughteredKid
abbrev burned (slaveForgot masterForgot : Bool) := slaveForgot && masterForgot

theorem textualCase  :
    ((words.drop 27).take 3 = ["ישחט", "טלה", "וגדי"]) ∧
    (mastersAnimal true true = true ∧ mastersAnimal true false = false ∧ mastersAnimal false false = true ∧ mastersAnimal false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 54).take 4 = ["שניהן", "יצאו", "לבית", "השריפה"]) ∧
    (burned true true = true ∧ burned true false = false ∧ burned false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SlaveWhoForgotWhichAnimal
