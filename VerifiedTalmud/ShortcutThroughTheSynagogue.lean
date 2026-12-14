import VerifiedTalmud.Catalog
/-! 29a:11–13. The first flag marks a path that preceded the synagogue. Rava’s explanation of the word kappendarya is not modeled; Rav Huna, cited by abbreviation, is not named. Rabbi Ḥelbo in Rav Huna’s name permits it, citing the verse about entering by one gate and leaving by another; the second flag marks entering to pray. -/
namespace Talmud.ShortcutThroughTheSynagogue
open Catalog

def paragraph11 : List String := ["אין", "עושין", "אותו", "קפנדריא:", "מאי", "קפנדריא", "אמר", "רבא", "קפנדריא", "כשמה", "מאי", "כשמה", "כמאן", "דאמר", "אדמקיפנא", "אדרי", "איעול", "בהא"]
def paragraph12 : List String := ["א\"ר", "אבהו", "אם", "היה", "שביל", "מעיקרא", "מותר"]
def paragraph13 : List String := ["אר\"נ", "בר", "יצחק", "הנכנס", "ע\"מ", "שלא", "לעשות", "קפנדריא", "מותר", "לעשותו", "קפנדריא", "וא\"ר", "חלבו", "אמר", "ר\"ה", "הנכנס", "לבהכ\"נ", "להתפלל", "מותר", "לעשותו", "קפנדריא", "שנא'", "(יחזקאל", "מו,", "ט)", "ובבא", "עם", "הארץ", "לפני", "ה'", "במועדים", "הבא", "דרך", "שער", "צפון", "להשתחוות", "יצא", "דרך", "שער", "נגב:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mayPass (pathBefore enteredToPray : Bool) := pathBefore || enteredToPray

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "קפנדריא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 19).take 3 = ["אבהו", "אם", "היה"]) else
  if p = «rabbi-helbo» then decide ((words.drop 37).take 2 = ["חלבו", "אמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-helbo» = true ∧
     (words.drop 20).take 5 = ["אם", "היה", "שביל", "מעיקרא", "מותר"]) ∧
    (mayPass true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-helbo» = true ∧
     (words.drop 42).take 4 = ["להתפלל", "מותר", "לעשותו", "קפנדריא"]) ∧
    (mayPass p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShortcutThroughTheSynagogue
