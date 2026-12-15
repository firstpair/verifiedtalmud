import VerifiedTalmud.Catalog
/-! 28b:15–16. The flags mark an error in an explicit mishna and a judge who is an expert of the court. An error in a mishna is reversed, so no one pays. Even for an error of discretion, an expert of the court is exempt from paying; a non-expert pays. -/
namespace Talmud.ExpertErringInDiscretionExempt
open Catalog

def paragraph15 : List String := ["גמ׳", "ותיפוק", "ליה", "דטעה", "בדבר", "משנה", "וטעה", "בדבר", "משנה", "חוזר"]
def paragraph16 : List String := ["חדא", "ועוד", "קאמר", "חדא", "דטעה", "בדבר", "משנה", "חוזר", "ועוד", "א\"נ", "בשיקול", "הדעת", "טעיתה", "מומחה", "לב\"ד", "אתה", "וכל", "המומחה", "לב\"ד", "פטור", "מלשלם:"]

def words : List String := paragraph15 ++ paragraph16
abbrev reversed (erredInMishna : Bool) : Bool := erredInMishna
abbrev pays (erredInMishna expert : Bool) : Bool := !erredInMishna && !expert

theorem textualCase (e : Bool) :
    ((words.drop 6).take 4 = ["וטעה", "בדבר", "משנה", "חוזר"]) ∧
    (reversed true = true ∧ pays true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 26).take 4 = ["וכל", "המומחה", "לב\"ד", "פטור"]) ∧
    (pays false true = false ∧ pays false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExpertErringInDiscretionExempt
