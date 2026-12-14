import VerifiedTalmud.Catalog
/-! 16a:6. Record the identification spoken in the story. Rabbi Dosa ben Harkinas, the speaker, is named in an earlier paragraph and is not modeled here. The question and the answer use the same name and patronymic. -/
namespace Talmud.AkivaRecognized
open Catalog

def words : List String := ["קרא", "עליו", "המקרא", "הזה", "(תהלים", "לז,", "כה)", "נער", "הייתי", "גם", "זקנתי", "ולא", "ראיתי", "צדיק", "נעזב", "וזרעו", "מבקש", "לחם", "תפסו", "והושיבו", "על", "מטה", "של", "זהב", "א\"ל", "רבי", "אמור", "לתלמידך", "אחר", "וישב", "א\"ל", "ומי", "הוא", "עקיבא", "בן", "יוסף", "א\"ל", "אתה", "הוא", "עקיבא", "בן", "יוסף", "ששמך", "הולך", "מסוף", "העולם", "ועד", "סופו", "שב", "בני", "שב", "כמותך", "ירבו", "בישראל"]

abbrev identifiedAs (p : Person) : Bool := decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 33).take 3 = ["עקיבא", "בן", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 11 = ["אתה", "הוא", "עקיבא", "בן", "יוסף", "ששמך", "הולך", "מסוף", "העולם", "ועד", "סופו"]) ∧
    (identifiedAs «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 5 = ["ומי", "הוא", "עקיבא", "בן", "יוסף"]) ∧
    (∀ p : Person, identifiedAs p = true → p = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AkivaRecognized
