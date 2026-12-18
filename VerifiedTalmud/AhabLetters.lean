import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AhabLetters
open Catalog

/- SOURCE: Sanhedrin 102b:9–10.
MODELING: Yohanan puts twenty-two regnal years alongside twenty-two letters. Test an exact correspondence as an interpretation of this comparison only. -/

def comparison (p : Person) (letters : Nat) := p=«rabbi-yochanan-b-napacha» ∧ letters=22

def reign (p : Person) (years : Nat) := p=«ahab» ∧ years=22

def attribution10 : List String := ["מפני", "שכיבד", "את", "התורה", "שניתנה", "בכ\"ב", "אותיות", "שנאמר", "(מלכים", "א", "כ,", "ב)", "וישלח", "מלאכים", "אל", "אחאב", "מלך", "ישראל", "העירה", "ויאמר", "לו", "כה", "אמר", "בן", "הדד", "כספך", "וזהבך", "לי", "הוא", "ונשיך", "ובניך", "הטובים", "לי", "הם", "כי", "אם", "כעת", "מחר", "אשלח", "את", "עבדי", "אליך", "וחפשו", "את", "ביתך", "ואת", "בתי", "עבדיך", "והיה", "כל", "מחמד", "עיניך", "ישימו", "בידם", "ולקחו", "ויאמר", "למלאכי", "בן", "הדד", "אמרו", "לאדוני", "המלך", "כל", "אשר", "שלחת", "(לעבדך)", "[אל", "עבדך]", "בראשונה", "אעשה", "והדבר", "הזה", "לא", "אוכל", "לעשות"]

def participant (p : Person) : Bool :=
  if p = «ben-hadad-unnumbered-sanhedrin» then decide ((attribution10.drop 21).take 4 = ["כה", "אמר", "בן", "הדד"]) else
  false

theorem noSurplus (years : Nat) (letters : Nat) (additional : Nat) : (participant «ben-hadad-unnumbered-sanhedrin» = true) ∧
    (comparison «rabbi-yochanan-b-napacha» letters → reign «ahab» years → years+additional=letters → additional=0) := by
  refine ⟨by decide, ?_⟩
  unfold comparison reign at *
  grind

theorem expandedAlphabet (years : Nat) (letters : Nat) (additional : Nat) : (participant «ben-hadad-unnumbered-sanhedrin» = true) ∧
    (comparison «rabbi-yochanan-b-napacha» letters → reign «ahab» years → letters+additional-years=additional ∧ (years<letters+additional ↔ 0<additional)) := by
  refine ⟨by decide, ?_⟩
  unfold comparison reign at *
  grind

end Talmud.AhabLetters
