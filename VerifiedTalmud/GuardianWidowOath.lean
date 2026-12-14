import VerifiedTalmud.Catalog
/-! 88b:3–5. Only if she became a guardian, and only about the future. A true second flag marks a guardian appointed by the court. The Rabbis hold the reverse. -/
namespace Talmud.GuardianWidowOath
open Catalog

def paragraph3 : List String := ["מתקיף", "לה", "רב", "ששת", "האי", "יורשין", "משביעין", "אותה", "בית", "דין", "משביעין", "אותה", "מיבעי", "ליה"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "ששת", "אהא", "הלכה", "מקבר", "בעלה", "לבית", "אביה", "או", "שחזר'", "לבית", "חמיה", "ולא", "נעשית", "אפוטרופיא", "אין", "היורשים", "משביעין", "אותה", "ואם", "נעשית", "אפוטרופיא", "יורשין", "משביעין", "אותה", "על", "העתיד", "לבא", "ואין", "משביעין", "אותה", "על", "מה", "שעבר", "ואתא", "ר\"ש", "למימר", "כל", "זמן", "שתובעת", "כתובתה", "יורשין", "משביעין", "אותה", "אינה", "תובעת", "כתובתה", "אין", "היורשין", "משביעין", "אותה"]
def paragraph5 : List String := ["וקמיפלגי", "בפלוגתא", "דאבא", "שאול", "ורבנן", "דתנן", "אפוטרופוס", "שמינהו", "אבי", "יתומים", "ישבע", "מינוהו", "בית", "דין", "לא", "ישבע", "אבא", "שאול", "אומר", "חילוף", "הדברים", "מינוהו", "בית", "דין", "ישבע", "מינהו", "אבי", "יתומים", "לא", "ישבע"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev oath (guardian future : Bool) := guardian && future
abbrev swears (abbaShaul courtAppointed : Bool) := if abbaShaul then courtAppointed else !courtAppointed

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["רב", "ששת", "האי"]) else
  if p = «abba-shaul» then decide ((words.drop 83).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (g f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 38).take 6 = ["יורשין", "משביעין", "אותה", "על", "העתיד", "לבא"]) ∧
    (oath g f = true ↔ g = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 88).take 9 = ["מינוהו", "בית", "דין", "ישבע", "מינהו", "אבי", "יתומים", "לא", "ישבע"]) ∧
    (swears true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GuardianWidowOath
