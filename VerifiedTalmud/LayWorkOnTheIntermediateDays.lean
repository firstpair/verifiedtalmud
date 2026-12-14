import VerifiedTalmud.Catalog
/-! 10b:3–4. The first flag marks the work of a craftsman, the second healing. Letting blood for an animal is healing and is permitted. Scrubbing is the work of a layman; pleating, as Rav Yitzḥak bar Ami reports from Rav Ḥisda, is the work of a craftsman. Rav Yitzḥak bar Ami has no catalog entry. -/
namespace Talmud.LayWorkOnTheIntermediateDays
open Catalog

def paragraph3 : List String := ["רבא", "שרא", "למישקל", "דמא", "לבהמה", "בחולא", "דמועדא", "א\"ל", "אביי", "תניא", "דמסייע", "לך", "מקיזין", "דם", "לבהמה", "ואין", "מונעין", "רפואה", "לבהמה", "בחולו", "של", "מועד"]
def paragraph4 : List String := ["רבא", "שרא", "לכסכוסי", "קירמי", "מ\"ט", "מעשה", "הדיוט", "הוא", "אמר", "רב", "יצחק", "בר", "אמי", "אמר", "רב", "חסדא", "קיטורי", "בירי", "אסיר", "מ\"ט", "מעשה", "אומן", "הוא"]

def words : List String := paragraph3 ++ paragraph4
abbrev allowedOnMoed (craftsman healing : Bool) : Bool := !craftsman || healing

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "שרא", "למישקל"]) else
  if p = «abaye» then decide ((words.drop 7).take 3 = ["א\"ל", "אביי", "תניא"]) else
  if p = «rav-chisda» then decide ((words.drop 35).take 4 = ["אמר", "רב", "חסדא", "קיטורי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 6 = ["מקיזין", "דם", "לבהמה", "ואין", "מונעין", "רפואה"]) ∧
    (allowedOnMoed c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 3 = ["מעשה", "הדיוט", "הוא"]) ∧
    (allowedOnMoed false h = true ∧ allowedOnMoed true false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LayWorkOnTheIntermediateDays
