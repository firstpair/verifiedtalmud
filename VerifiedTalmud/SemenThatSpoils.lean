import VerifiedTalmud.Catalog
/-! 86b:4. The first flag marks anxiety over the mitzvot, the second eating creeping creatures. Either makes the body hot so that semen spoils. The flags are as before. Gentiles eat creeping creatures, which also heat the body. The dilemma ends in teiku. -/
namespace Talmud.SemenThatSpoils
open Catalog

def words : List String := ["בעי", "רב", "פפא", "שכבת", "זרע", "של", "ישראל", "במעי", "כותית", "מהו", "ישראל", "דדאיגי", "במצות", "חביל", "גופייהו", "עכו\"ם", "דלא", "דאיגי", "במצות", "לא", "או", "דילמא", "כיון", "דאכלין", "שקצים", "ורמשים", "חביל", "גופייהו", "ואם", "תמצי", "לומר", "כיון", "דאכלי", "שקצים", "ורמשים", "חביל", "גופייהו", "במעי", "בהמה", "מהו", "אשה", "(היא)", "דאית", "לה", "פרוזדור", "מסרחת", "אבל", "בהמה", "דלית", "לה", "פרוזדור", "לא", "או", "דילמא", "ל\"ש", "תיקו:"]

abbrev bodyHot (worried eatsVermin : Bool) : Bool := worried || eatsVermin

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 5 = ["ישראל", "דדאיגי", "במצות", "חביל", "גופייהו"]) ∧
    (bodyHot true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 6 = ["כיון", "דאכלין", "שקצים", "ורמשים", "חביל", "גופייהו"]) ∧
    (bodyHot w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SemenThatSpoils
