import VerifiedTalmud.Catalog
/-! 6a:5–6. The first flag marks fatigued knees, the second that one did not exert himself; then, Rava says, the fatigue comes from the demons. The first flag marks the ashes in the eyes, the second that the tube was sealed against theft and harm; Rav Beivai bar Abaye performed it, saw the demons and was harmed. -/
namespace Talmud.FootprintsOfTheDemons
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "האי", "דוחקא", "דהוי", "בכלה", "מנייהו", "הוי", "הני", "ברכי", "דשלהי", "מנייהו", "הני", "מאני", "דרבנן", "דבלו", "מחופיא", "דידהו", "הני", "כרעי", "דמנקפן", "מנייהו"]
def paragraph6 : List String := ["האי", "מאן", "דבעי", "למידע", "להו", "לייתי", "קיטמא", "נהילא", "ונהדר", "אפורייה", "ובצפרא", "חזי", "כי", "כרעי", "דתרנגולא", "האי", "מאן", "דבעי", "למחזינהו", "ליתי", "שלייתא", "דשונרתא", "אוכמתא", "בת", "אוכמתא", "בוכרתא", "בת", "בוכרתא", "ולקליה", "בנורא", "ולשחקיה", "ולימלי", "עיניה", "מניה", "וחזי", "להו", "ולשדייה", "בגובתא", "דפרזלא", "ולחתמי'", "בגושפנקא", "דפרזלא", "דילמא", "גנבי", "מניה", "ולחתום", "פומיה", "כי", "היכי", "דלא", "ליתזק", "רב", "ביבי", "בר", "אביי", "עבד", "הכי", "חזא", "ואתזק", "בעו", "רבנן", "רחמי", "עליה", "ואתסי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev fromDemons (fatigue noExertion : Bool) := fatigue && noExertion
abbrev seesThem (afterbirthAshes sealedTube : Bool) := afterbirthAshes && sealedTube

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "האי"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 73).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 8).take 4 = ["הני", "ברכי", "דשלהי", "מנייהו"]) ∧
    (fromDemons true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 73).take 8 = ["רב", "ביבי", "בר", "אביי", "עבד", "הכי", "חזא", "ואתזק"]) ∧
    (seesThem true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FootprintsOfTheDemons
