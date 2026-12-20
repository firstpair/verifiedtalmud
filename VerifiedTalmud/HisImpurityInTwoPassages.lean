import VerifiedTalmud.Catalog
/-! 7b:1. Model the verbal analogy as a rule requiring both the pairing of expressions and the sanctuary interpretation of the comparison passage. The pairing alone cannot choose a subject. The next question assigns a separate role to the remaining term. Hold sanctuary scope fixed and compare requiring contact with including the additional case involving a bird. -/
namespace Talmud.HisImpurityInTwoPassages
open Catalog

def words : List String := ["וכתיב", "התם", "(במדבר", "יט,", "יג)", "טמא", "יהיה", "עוד", "טומאתו", "בו", "מה", "להלן", "טומאת", "מקדש", "אף", "כאן", "טומאת", "מקדש"]
def context7ap17 : List String := ["אלא", "אמר", "רבא", "אתיא", "טומאתו", "טומאתו", "כתיב", "הכא", "(ויקרא", "ה,", "ג)", "לכל", "טומאתו"]
def context7bp2 : List String := ["ואלא", "בה", "למה", "לי"]
def context7bp3 : List String := ["לרבות", "נבלת", "עוף", "טהור"]
def context7bp4 : List String := ["הא", "אמרת", "בה", "מיעוטא", "הוא", "משום", "דמיעוטא", "הוא", "אייתר", "כתיב", "(ויקרא", "ה,", "ג)", "או", "כי", "יגע", "דבר", "נגיעה", "אין", "דלאו", "בר", "נגיעה", "לא", "וכתיב", "בה", "מיעוטא", "הוה", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבו':"]


def transfer (paired known : Bool) := paired && known

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context7ap17.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem twoConditions (p : Bool) :
    (inPassage «rava» = true ∧
     (context7ap17.drop 3).take 3 = ["אתיא", "טומאתו", "טומאתו"] ∧
     (context7ap17.drop 11).take 2 = ["לכל", "טומאתו"] ∧
     (words.drop 5).take 5 = ["טמא", "יהיה", "עוד", "טומאתו", "בו"] ∧
     (words.drop 10).take 8 = ["מה", "להלן", "טומאת", "מקדש", "אף", "כאן", "טומאת", "מקדש"]) ∧
    (transfer p true ≠ transfer p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem distinctJob (touches bird : Bool) :
    ((context7bp2.drop 0).take 4 = ["ואלא", "בה", "למה", "לי"] ∧
     (context7bp3.drop 0).take 4 = ["לרבות", "נבלת", "עוף", "טהור"] ∧
     (context7bp4.drop 26).take 4 = ["הוה", "מיעוט", "אחר", "מיעוט"] ∧
     (words.drop 14).take 4 = ["אף", "כאן", "טומאת", "מקדש"]) ∧
    ((transfer true true && (touches || bird)) ≠ transfer true touches ↔ touches = false ∧ bird = true) := by
  refine ⟨by decide, ?_⟩
  cases touches <;> cases bird <;> decide

end Talmud.HisImpurityInTwoPassages
