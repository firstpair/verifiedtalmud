import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReputationExample
open Catalog

/- SOURCE: Yoma 86a:12–13.
MODELING: Abaye quotes two contrasting portraits. Assume the shared study qualifications. Separate civil dealings in the positive case from dishonest dealings and harsh speech together in the negative case. Do not predict actual public reactions. -/

def reports (p : Person) (civil honest gentle praise blame : Prop) :=
 p=abaye ∧ (civil → praise) ∧ (¬honest ∧ ¬gentle → blame)

def attribution12 : List String := ["אביי", "אמר", "כדתניא", "(דברים", "ו,", "ה)", "ואהבת", "את", "ה'", "אלהיך", "שיהא", "שם", "שמים", "מתאהב", "על", "ידך", "שיהא", "קורא", "ושונה", "ומשמש", "ת\"ח", "ויהא", "משאו", "ומתנו", "בנחת", "עם", "הבריות", "מה", "הבריות", "אומרות", "עליו", "אשרי", "אביו", "שלמדו", "תורה", "אשרי", "רבו", "שלמדו", "תורה", "אוי", "להם", "לבריות", "שלא", "למדו", "תורה", "פלוני", "שלמדו", "תורה", "ראו", "כמה", "נאים", "דרכיו", "כמה", "מתוקנים", "מעשיו", "עליו", "הכתוב", "אומר", "(ישעיהו", "מט,", "ג)", "ויאמר", "לי", "עבדי", "אתה", "ישראל", "אשר", "בך", "אתפאר"]
def attribution13 : List String := ["אבל", "מי", "שקורא", "ושונה", "ומשמש", "ת\"ח", "ואין", "משאו", "ומתנו", "באמונה", "ואין", "דבורו", "בנחת", "עם", "הבריות", "מה", "הבריות", "אומרות", "עליו", "אוי", "לו", "לפלוני", "שלמד", "תורה", "אוי", "לו", "לאביו", "שלמדו", "תורה", "אוי", "לו", "לרבו", "שלמדו", "תורה", "פלוני", "שלמד", "תורה", "ראו", "כמה", "מקולקלין", "מעשיו", "וכמה", "מכוערין", "דרכיו", "ועליו", "הכתוב", "אומר", "(יחזקאל", "לו,", "כ)", "באמור", "להם", "עם", "ה'", "אלה", "ומארצו", "יצאו"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution12.drop 58).take 1 = ["(ישעיהו"]) else
  if p = «ezekiel» then decide ((attribution13.drop 47).take 1 = ["(יחזקאל"]) else
  false

theorem alternatives : (participant «isaiah» = true ∧
     participant «ezekiel» = true) ∧
    (reports abaye True True True True False ∧ reports abaye False False False False True) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

theorem neither (c h g : Prop) : (participant «isaiah» = true ∧
     participant «ezekiel» = true) ∧
    (reports abaye c h g False False ↔ ¬c ∧ (h ∨ g)) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

end Talmud.ReputationExample
