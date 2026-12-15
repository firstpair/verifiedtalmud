import VerifiedTalmud.Catalog
/-! 63b:2–4. If he said “I do not want you to receive it for her, but deliver it”, the agent became his agent for delivery and he may retract; the second flag marks that refusal. “Deliver” lets him retract, “here you are” does not; the first flag marks “deliver”. The Gemara attributes the baraita to Rabbi Natan (the Tanna); Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.DeliverOrHereYouAre
open Catalog

def paragraph2 : List String := ["ת\"ש", "לפיכך", "אם", "אמר", "לו", "הבעל", "אי", "אפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה", "רצה", "לחזור", "יחזור", "טעמא", "דאמר", "אי", "אפשי", "הא", "לא", "אמר", "אי", "אפשי", "רצה", "לחזור", "לא", "יחזור"]
def paragraph3 : List String := ["מאי", "לאו", "בהילך", "ור'", "נתן", "לא", "בהולך", "ורבי"]
def paragraph4 : List String := ["ת\"ש", "הולך", "גט", "זה", "לאשתי", "רצה", "לחזור", "יחזור", "הילך", "גט", "זה", "לאשתי", "רצה", "לחזור", "לא", "יחזור", "מאן", "שמעת", "ליה", "דאמר", "בהולך", "רצה", "לחזור", "יחזור", "ר'", "נתן", "וקאמר", "בהילך", "רצה", "לחזור", "לא", "יחזור", "ש\"מ", "הילך", "כזכי", "דמי", "ש\"מ"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayRetract (saidDeliver refusedReceipt : Bool) : Bool := saidDeliver || refusedReceipt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 33).take 2 = ["ור'", "נתן"]) else
  if p = «rabi» then decide ((words.drop 36).take 2 = ["בהולך", "ורבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 8 = ["אי", "אפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה"]) ∧
    (mayRetract d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 46).take 8 = ["הילך", "גט", "זה", "לאשתי", "רצה", "לחזור", "לא", "יחזור"]) ∧
    (mayRetract true r = true ∧ mayRetract false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeliverOrHereYouAre
