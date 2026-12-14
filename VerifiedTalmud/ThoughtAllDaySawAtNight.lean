import VerifiedTalmud.Catalog
/-! 56a:1. The first flag says the dream’s content was told to him, the second that he thought about it all day. He thought about it all day and saw it at night. The Caesar’s interlocutor is left unnamed, since the Hebrew gives the patronymic (חנינא) in parentheses. He sees it only if he was told and then dwelled on it all day. -/
namespace Talmud.ThoughtAllDaySawAtNight
open Catalog

def words : List String := ["אמר", "ליה", "קיסר", "לר'", "יהושע", "בר'", "(חנינא)", "אמריתו", "דחכמיתו", "טובא", "אימא", "לי", "מאי", "חזינא", "בחלמאי", "אמר", "ליה", "חזית", "דמשחרי", "לך", "פרסאי", "וגרבי", "בך", "ורעיי", "בך", "שקצי", "בחוטרא", "דדהבא", "הרהר", "כוליה", "יומא", "ולאורתא", "חזא", "אמר", "ליה", "שבור", "מלכא", "לשמואל", "אמריתו", "דחכמיתו", "טובא", "אימא", "לי", "מאי", "חזינא", "בחלמאי", "אמר", "ליה", "חזית", "דאתו", "רומאי", "ושבו", "לך", "וטחני", "בך", "קשייתא", "ברחייא", "דדהבא", "הרהר", "כוליה", "יומא", "ולאורתא", "חזא"]

abbrev dreamsIt (toldInterpretation thoughtAllDay : Bool) : Bool := toldInterpretation && thoughtAllDay

def inPassage (p : Person) : Bool :=
  if p = «king-shapur» then decide ((words.drop 35).take 2 = ["שבור", "מלכא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 5 = ["הרהר", "כוליה", "יומא", "ולאורתא", "חזא"]) ∧
    (dreamsIt true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 8 = ["אמריתו", "דחכמיתו", "טובא", "אימא", "לי", "מאי", "חזינא", "בחלמאי"]) ∧
    (dreamsIt a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThoughtAllDaySawAtNight
