import VerifiedTalmud.Catalog
/-! 33a:13–14. “Answer” there, by the Levites, is in the sacred tongue, so “answer” here is too; the flags mark the analogy and the Levites’ Hebrew. From “voice” and “voice”: Moses spoke and God answered him in a voice, in the sacred tongue; the model’s source of the analogy is Moses. -/
namespace Talmud.LevitesAnswerInTheVoiceOfMoses
open Catalog

def paragraph13 : List String := ["ואלו", "נאמרין", "בלשון", "הקודש", "מקרא", "ביכורים", "וחליצה", "כו'", "עד", "מקרא", "ביכורים", "כיצד", "(דברים", "כו,", "ה)", "וענית", "ואמרת", "לפני", "ה'", "אלהיך", "ולהלן", "הוא", "אומר", "(דברים", "כז,", "יד)", "וענו", "הלוים", "ואמרו", "אל", "כל", "איש", "ישראל", "מה", "ענייה", "האמורה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלה\"ק"]
def paragraph14 : List String := ["ולוים", "גופייהו", "מנלן", "אתיא", "קול", "קול", "ממשה", "כתיב", "הכא", "קול", "רם", "וכתיב", "התם", "(שמות", "יט,", "יט)", "משה", "ידבר", "והאלהים", "יעננו", "בקול", "מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]

def words : List String := paragraph13 ++ paragraph14
abbrev hebrewOnly (answeringAnalogy levitesHebrew : Bool) : Bool := answeringAnalogy && levitesHebrew
abbrev voiceSource (p : Person) : Bool := decide (p = «moses»)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 48).take 1 = ["ממשה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 33).take 6 = ["מה", "ענייה", "האמורה", "להלן", "בלשון", "הקודש"]) ∧
    (hebrewOnly true true = true ∧ hebrewOnly a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 45).take 4 = ["אתיא", "קול", "קול", "ממשה"]) ∧
    (∀ p : Person, voiceSource p = true → p = «moses») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.LevitesAnswerInTheVoiceOfMoses
