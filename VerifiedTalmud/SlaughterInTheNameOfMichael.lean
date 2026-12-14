import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:12–14. Count seas, rivers, deserts, the sun, the moon, the stars and constellations (one entry), Michael the great minister and the small worm, one each. The flags mark a figure of the sun or moon, a human face and a dragon. Abaye explains that these are the important figures people fashion in order to worship them. -/
namespace Talmud.SlaughterInTheNameOfMichael
open Catalog

def paragraph12 : List String := ["גמ׳", "למימרא", "דלהני", "הוא", "דפלחי", "להו", "למידי", "אחרינא", "לא", "ורמינהי", "השוחט", "לשום", "ימים", "לשום", "נהרות", "לשום", "מדבר", "לשום", "חמה", "לשום", "לבנה", "לשום", "כוכבים", "ומזלות", "לשום", "מיכאל", "שר", "הגדול", "לשום", "שילשול", "קטן", "הרי", "אלו", "זבחי", "מתים"]
def paragraph13 : List String := ["אמר", "אביי", "מיפלח", "לכל", "דמשכחי", "פלחי", "מיצר", "ומפלחי", "הני", "תלתא", "דחשיבי", "ציירי", "להו", "ופלחי", "להו", "למידי", "אחרינא", "לנוי", "בעלמא", "עבדי", "להו"]
def paragraph14 : List String := ["מנקיט", "רב", "ששת", "חומרי", "מתנייתא", "ותני", "כל", "המזלות", "מותרין", "חוץ", "ממזל", "חמה", "ולבנה", "וכל", "הפרצופין", "מותרין", "חוץ", "מפרצוף", "אדם", "וכל", "הצורות", "מותרות", "חוץ", "מצורת", "דרקון"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev offeringsToTheDead (s r d sun moon stars mic worm : Nat) : Nat := s + r + d + sun + moon + stars + mic + worm
abbrev forbiddenFind (sunOrMoon humanFace dragon : Bool) := sunOrMoon || humanFace || dragon

def inPassage (p : Person) : Bool :=
  if p = «michael» then decide ((words.drop 25).take 3 = ["מיכאל", "שר", "הגדול"]) else
  if p = «abaye» then decide ((words.drop 35).take 3 = ["אמר", "אביי", "מיפלח"]) else
  if p = «rav-sheshet» then decide ((words.drop 56).take 3 = ["מנקיט", "רב", "ששת"]) else
  false

theorem textualCase (s r d sun moon stars mic worm : Nat) :
    (inPassage «michael» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 24).take 11 = ["לשום", "מיכאל", "שר", "הגדול", "לשום", "שילשול", "קטן", "הרי", "אלו", "זבחי", "מתים"]) ∧
    (s = 1 → r = 1 → d = 1 → sun = 1 → moon = 1 → stars = 1 → mic = 1 → worm = 1 → offeringsToTheDead s r d sun moon stars mic worm = 8) := by
  refine ⟨by decide, ?_⟩
  unfold offeringsToTheDead
  omega

theorem consequence (s f d : Bool) :
    (inPassage «michael» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 62).take 7 = ["כל", "המזלות", "מותרין", "חוץ", "ממזל", "חמה", "ולבנה"] ∧
     (words.drop 78).take 3 = ["חוץ", "מצורת", "דרקון"]) ∧
    (forbiddenFind s f d = false ↔ s = false ∧ f = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases d <;> decide

end Talmud.SlaughterInTheNameOfMichael
