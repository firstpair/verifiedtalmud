import VerifiedTalmud.Catalog
/-! 26b:2–6. Five live in the courtyard and one forgot. According to Rabbi Eliezer one general renunciation is enough; according to the Rabbis he renounces to each of the other four. -/
namespace Talmud.FiveInACourtyard
open Catalog

def paragraph2 : List String := ["כשתימצי", "לומר", "לדברי", "ר'", "אליעזר", "המבטל", "רשות", "חצירו", "רשות", "ביתו", "ביטל", "לרבנן", "המבטל", "רשות", "חצירו", "רשות", "ביתו", "לא", "ביטל"]
def paragraph3 : List String := ["פשיטא"]
def paragraph4 : List String := ["אמר", "רחבה", "אנא", "ורב", "הונא", "בר", "חיננא", "תרגימנא", "לא", "נצרכא", "אלא", "לחמשה", "ששרוין", "בחצר", "אחד", "ושכח", "אחד", "מהן", "ולא", "עירב"]
def paragraph5 : List String := ["לדברי", "ר\"א", "כשהוא", "מבטל", "רשותו", "אין", "צריך", "לבטל", "לכל", "אחד", "וא'"]
def paragraph6 : List String := ["לרבנן", "כשהוא", "מבטל", "רשותו", "צריך", "לבטל", "לכל", "אחד", "ואחד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev renunciations (eachOne : Bool) (others : Nat) : Nat := if eachOne then others else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["אליעזר"]) else
  if p = «rahava» then decide ((words.drop 21).take 1 = ["רחבה"]) else
  if p = «rav-huna-b-chinana» then decide ((words.drop 24).take 3 = ["הונא", "בר", "חיננא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     (words.drop 31).take 9 = ["לחמשה", "ששרוין", "בחצר", "אחד", "ושכח", "אחד", "מהן", "ולא", "עירב"]) ∧
    (n = 5 → n - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k j : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     (words.drop 55).take 5 = ["צריך", "לבטל", "לכל", "אחד", "ואחד"]) ∧
    (k = renunciations true 4 → j = renunciations false 4 → k = 4 ∧ j = 1) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1 h2
  decide

end Talmud.FiveInACourtyard
