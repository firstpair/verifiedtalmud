import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HiddenRites
open Catalog
set_option autoImplicit false

def sources (p : Person) (h a s : Prop) := p=«rabbi-akiva» ∧ ((h ∨ a) ∧ (¬s ∨ a))

def attribution11 : List String := ["ור\"ע", "אשכחן", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "דאסורה", "מיד", "דישראל", "עד", "שתעבד", "מנלן", "אמר", "רב", "יהודה", "אמר", "קרא", "(דברים", "כז,", "טו)", "ושם", "בסתר", "עד", "שיעשה", "לה", "דברים", "שבסתר"]
def attribution12 : List String := ["ואידך", "ההוא", "מיבעיא", "ליה", "לכדרבי", "יצחק", "דא\"ר", "יצחק", "מנין", "לעבודת", "כוכבים", "של", "ישראל", "שטעונה", "גניזה", "שנאמר", "ושם", "בסתר"]
def attribution13 : List String := ["ואידך", "נפקא", "ליה", "מדרב", "חסדא", "אמר", "רב", "דאמר", "רב", "חסדא", "אמר", "רב", "מנין", "לעבודת", "כוכבים", "של", "ישראל", "שטעונה", "גניזה", "שנאמר", "(דברים", "טז,", "כא)", "לא", "תטע", "לך", "אשרה", "כל", "עץ", "אצל", "מזבח", "מה", "מזבח", "טעון", "גניזה", "אף", "אשרה", "טעונה", "גניזה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 14).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yitzhak» then decide ((attribution12.drop 6).take 2 = ["דא\"ר", "יצחק"]) else
  if p = «rav-chisda» then decide ((attribution13.drop 3).take 2 = ["מדרב", "חסדא"]) else
  if p = «rav» then decide ((attribution13.drop 7).take 5 = ["דאמר", "רב", "חסדא", "אמר", "רב"]) else
  false

theorem occupied (h a : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav» = true) ∧
    (sources «rabbi-akiva» h a True ↔ a) := by
  refine ⟨by decide, ?_⟩
  unfold sources at *
  grind

theorem difference (h a : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav» = true) ∧
    ((sources «rabbi-akiva» h a False ∧ ¬ sources «rabbi-akiva» h a True) ↔ h ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold sources at *
  grind

end Talmud.HiddenRites
