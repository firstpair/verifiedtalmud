import VerifiedTalmud.Catalog
/-! 24b:7–9. The flags mark an offering of the day and a Shabbat or Festival day. “The burnt offering of Shabbat on its Shabbat” excludes a weekday burnt offering on Shabbat. From “that alone may be done for you”: food itself, not its preparations, and not circumcision out of its time. Rav Ashi gives a third source, the word shabbaton. -/
namespace Talmud.ThreeSourcesForFestivalOfferings
open Catalog

def paragraph7 : List String := ["אביי", "אמר", "אמר", "קרא", "(במדבר", "כח,", "י)", "עולת", "שבת", "בשבתו", "ולא", "עולת", "חול", "בשבת", "ולא", "עולת", "חול", "ביו\"ט"]
def paragraph8 : List String := ["רבא", "אמר", "אמר", "קרא", "(שמות", "יב,", "טז)", "הוא", "לבדו", "יעשה", "לכם", "הוא", "ולא", "מכשירין", "לבדו", "ולא", "מילה", "שלא", "בזמנה", "דאתיא", "בק\"ו"]
def paragraph9 : List String := ["רב", "אשי", "אמר", "(שבת)", "(ויקרא", "כג,", "ג)", "שבתון"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev offeredOn (shabbatOffering dayIsShabbat : Bool) : Bool := !dayIsShabbat || shabbatOffering
abbrev allowedOnFestival (foodItself enabling : Bool) : Bool := foodItself && !enabling

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rava» then decide ((words.drop 18).take 2 = ["רבא", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 39).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 4 = ["ולא", "עולת", "חול", "בשבת"]) ∧
    (offeredOn false true = false ∧ offeredOn s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 32).take 5 = ["לבדו", "ולא", "מילה", "שלא", "בזמנה"]) ∧
    (allowedOnFestival true true = false ∧ allowedOnFestival f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeSourcesForFestivalOfferings
