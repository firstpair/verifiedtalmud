import VerifiedTalmud.Catalog
/-! 104b:6. The passage gives three alternative readings: one who weeps at night is heard, the stars and constellations weep with him, and whoever hears him weeps too. The first flag marks hearing the weeping, the second that it was his neighbour. Hearing his neighbour weep at night for her son, Rabban Gamliel wept with her. He is left unnamed: the plain catalog entry fixes Rabban Gamliel of Yavneh, which the story does not settle. -/
namespace Talmud.WeepingAtNight
open Catalog

def words : List String := ["ד\"א", "בלילה", "שכל", "הבוכה", "בלילה", "קולו", "נשמע", "ד\"א", "בלילה", "שכל", "הבוכה", "בלילה", "כוכבים", "ומזלות", "בוכין", "עמו", "ד\"א", "בלילה", "שכל", "הבוכה", "בלילה", "השומע", "קולו", "בוכה", "כנגדו", "מעשה", "באשה", "אחת", "שכנתו", "של", "רבן", "גמליאל", "שמת", "בנה", "והיתה", "בוכה", "עליו", "בלילה", "שמע", "רבן", "גמליאל", "קולה", "ובכה", "כנגדה", "עד", "שנשרו", "ריסי", "עיניו", "למחר", "הכירו", "בו", "תלמידיו", "והוציאוה", "משכונתו"]

abbrev readings : List String := ["voice heard", "stars weep", "hearer weeps"]
abbrev wept (heard neighbour : Bool) := heard && neighbour

theorem textualCase  :
    ((words.drop 2).take 5 = ["שכל", "הבוכה", "בלילה", "קולו", "נשמע"]) ∧
    (readings.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n h : Bool) :
    ((words.drop 28).take 6 = ["שכנתו", "של", "רבן", "גמליאל", "שמת", "בנה"]) ∧
    (wept true true = true ∧ wept false n = false ∧ wept h false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

end Talmud.WeepingAtNight
