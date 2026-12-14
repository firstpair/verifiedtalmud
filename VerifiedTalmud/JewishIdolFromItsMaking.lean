import VerifiedTalmud.Catalog
/-! 52a:3–4. The flags mark that the idol belongs to a Jew and that it has been worshipped. A gentile’s idol is forbidden only once worshipped; on the Gemara’s reasoning a Jew’s idol is forbidden at once. The flags mark that the idol was made and that it was worshipped. The verse “the calf that you had made” places the sin at the making, before any worship. -/
namespace Talmud.JewishIdolFromItsMaking
open Catalog

def paragraph3 : List String := ["ורבי", "ישמעאל", "אשכחן", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "דאין", "אסורה", "עד", "שתעבד", "דישראל", "דאסורה", "מיד", "מנא", "ליה", "סברא", "הוא", "מדעובד", "כוכבים", "עד", "שתעבד", "דישראל", "אסורה", "מיד", "אימא", "דישראל", "כלל", "וכלל", "לא", "השתא", "גניזה", "בעיא", "איתסורי", "לא", "מיתסרא"]
def paragraph4 : List String := ["ואימא", "כדעובד", "כוכבים", "אמר", "קרא", "(דברים", "ט,", "כא)", "ואת", "חטאתכם", "אשר", "עשיתם", "את", "העגל", "משעת", "עשייה", "קם", "ליה", "בחטא"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenIdol (jewish worshipped : Bool) : Bool := jewish || worshipped
abbrev sinFrom (made worshipped : Bool) : Bool := made || worshipped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["ורבי", "ישמעאל", "אשכחן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 6 = ["סברא", "הוא", "מדעובד", "כוכבים", "עד", "שתעבד"]) ∧
    (forbiddenIdol true w = true ∧ (forbiddenIdol false w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 51).take 5 = ["משעת", "עשייה", "קם", "ליה", "בחטא"]) ∧
    (sinFrom true w = true ∧ (sinFrom false w = true → w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.JewishIdolFromItsMaking
