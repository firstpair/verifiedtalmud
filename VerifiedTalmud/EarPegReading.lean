import VerifiedTalmud.Catalog
/-! 5a:13–14. A true flag stands for rain, the answer given to the objection from the psalm. The flag records hearing something improper. -/
namespace Talmud.EarPegReading
open Catalog

def paragraph13 : List String := ["מיתיבי", "(תהלים", "יט,", "ב)", "השמים", "מספרים", "כבוד", "אל", "ומעשה", "ידיו", "מגיד", "הרקיע", "הכי", "קאמר", "מעשה", "ידיהם", "של", "צדיקים", "מי", "מגיד", "הרקיע", "ומאי", "ניהו", "מטר"]
def paragraph14 : List String := ["דרש", "בר", "קפרא", "מאי", "דכתיב", "(דברים", "כג,", "יד)", "ויתד", "תהיה", "לך", "על", "אזנך", "אל", "תקרי", "אזנך", "אלא", "על", "אוזנך", "שאם", "ישמע", "אדם", "דבר", "שאינו", "הגון"]

def words : List String := paragraph13 ++ paragraph14
abbrev declared (rain : Bool) := rain
abbrev plug (improper : Bool) := improper

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 25).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 21).take 3 = ["ומאי", "ניהו", "מטר"]) ∧
    (declared r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 43).take 6 = ["שאם", "ישמע", "אדם", "דבר", "שאינו", "הגון"]) ∧
    (plug h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EarPegReading
