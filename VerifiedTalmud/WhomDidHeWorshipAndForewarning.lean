import VerifiedTalmud.Catalog
/-! 40b:20–21. Sacrifice, burning incense, libation and bowing: four. The flags mark that he was forewarned and that he committed the act. “And he sees her nakedness” teaches that he is punished only once they made him see the reason, that is, after forewarning. -/
namespace Talmud.WhomDidHeWorshipAndForewarning
open Catalog

def paragraph20 : List String := ["העובד", "ע\"ז", "את", "מי", "עבד", "לפעור", "עבד", "למרקוליס", "עבד", "ובמה", "עבד", "בזיבוח", "בקיטור", "בניסוך", "בהשתחואה"]
def paragraph21 : List String := ["אמר", "עולא", "מניין", "להתראה", "מן", "התורה", "שנאמר", "(ויקרא", "כ,", "יז)", "ואיש", "אשר", "יקח", "את", "אחותו", "בת", "אביו", "או", "בת", "אמו", "וראה", "את", "ערותה", "אטו", "בראייה", "תליא", "מילתא", "אלא", "עד", "שיראוהו", "טעמו", "של", "דבר", "אם", "אינו", "ענין", "לכרת"]

def words : List String := paragraph20 ++ paragraph21
abbrev manners : List String := ["zibbuach","kittur","nissukh","hishtachavaya"]
abbrev liableAfterWarning (forewarned committed : Bool) : Bool := forewarned && committed

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 16).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 11).take 4 = ["בזיבוח", "בקיטור", "בניסוך", "בהשתחואה"]) ∧
    (manners.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f c : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 17).take 4 = ["מניין", "להתראה", "מן", "התורה"]) ∧
    (liableAfterWarning f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.WhomDidHeWorshipAndForewarning
