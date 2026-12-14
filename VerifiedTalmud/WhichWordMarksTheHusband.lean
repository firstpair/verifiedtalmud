import VerifiedTalmud.Catalog
/-! 113a:3–4. A word distinguishes one verse only if the other lacks it. Rabba bar Rav Sheila’s proposal fails because both verses have the word. The same objection is raised against Rav Naḥman bar Yitzḥak’s proposal. -/
namespace Talmud.WhichWordMarksTheHusband
open Catalog

def paragraph3 : List String := ["דכולי", "עלמא", "מיהת", "ממטה", "למטה", "אחר", "בסיבת", "הבעל", "הכתוב", "מדבר", "מאי", "משמע", "סימן", "אמר", "רבה", "בר", "רב", "שילא", "אמר", "קרא", "איש", "תרוייהו", "איש", "כתיב", "בהו"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "אמר", "קרא", "ידבקו", "תרוייהו", "ידבקו", "כתיב", "בהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev marks (inFirstVerse inSecondVerse : Bool) := inFirstVerse && !inSecondVerse

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 14).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 27).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 5 = ["איש", "תרוייהו", "איש", "כתיב", "בהו"]) ∧
    (marks true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 33).take 5 = ["ידבקו", "תרוייהו", "ידבקו", "כתיב", "בהו"]) ∧
    (marks f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhichWordMarksTheHusband
