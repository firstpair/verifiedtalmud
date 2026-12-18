import VerifiedTalmud.Catalog
import VerifiedTalmud.ThePublicHalfOfTheSpeechDistinction
/-! 16a:20–23. Track the heifer for unknown identity and the tunic for the known but unwarned case in this reply. A known, warned offender is outside those two examples. Use the opening words on 16b and its existing incense and robe model. Private speech selects incense and public speech selects the robe. -/
namespace Talmud.ResolvingTwoAtonementQuestions
open Catalog

def paragraph20 : List String := ["קשיא", "שפיכות", "דמים", "אשפיכות", "דמים", "קשיא", "לשון", "הרע", "אלשון", "הרע"]
def paragraph21 : List String := ["שפיכות", "דמים", "אשפיכות", "דמים", "לא", "קשיא", "הא", "דידיע", "מאן", "קטליה", "הא", "דלא", "ידיע", "מאן", "קטליה"]
def paragraph22 : List String := ["דידיע", "מאן", "קטליה", "בר", "קטלא", "הוא", "במזיד", "ולא", "אתרו", "ביה"]
def paragraph23 : List String := ["לשון", "הרע", "אלשון", "הרע", "ל\"ק", "הא", "בצינעא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
abbrev blood1466 (known warned : Bool) := (!known, known && !warned)
abbrev speech1466 := Talmud.ThePublicHalfOfTheSpeechDistinction.atonement454

theorem textualCase (k w : Bool) :
    ((words.drop 16).take 9 = ["הא", "דידיע", "מאן", "קטליה", "הא", "דלא", "ידיע", "מאן", "קטליה"] ∧
     (words.drop 31).take 4 = ["במזיד", "ולא", "אתרו", "ביה"]) ∧
    (blood1466 k w = (false,false) ↔ k = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> decide

theorem consequence (p : Bool) :
    ((words.drop 35).take 7 = ["לשון", "הרע", "אלשון", "הרע", "ל\"ק", "הא", "בצינעא"]) ∧
    (Talmud.ThePublicHalfOfTheSpeechDistinction.words = ["הא","בפרהסיא"] ∧ (speech1466 p = (true,false) ↔ p = false) ∧ (speech1466 p = (false,true) ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ResolvingTwoAtonementQuestions
