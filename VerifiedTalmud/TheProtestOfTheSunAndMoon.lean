import VerifiedTalmud.Catalog
/-! 39b:14. The preceding narrative identifies the human cause as that of Moses. The sun and moon protested on his behalf but continued to shine despite being worshiped. The homily reads Habakkuk as placing the daily summons before the renewed illumination. With discrete times this requires a positive interval. -/
namespace Talmud.TheProtestOfTheSunAndMoon
open Catalog

def words : List String := ["באותה", "שעה", "ירה", "בהן", "חיצים", "וחניתות", "אמר", "להם", "בכל", "יום", "ויום", "משתחוים", "לכם", "ואתם", "מאירים", "בכבודי", "לא", "מחיתם", "בכבוד", "בשר", "ודם", "מחיתם", "ובכל", "יום", "ויום", "יורין", "בהן", "חיצין", "וחניתות", "ומאירים", "שנאמר", "(חבקוק", "ג,", "יא)", "לאור", "חציך", "יהלכו", "וגו'"]

abbrev consistent752 (divine human : Bool) := human = true → divine = true

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 18).take 3 = ["בכבוד", "בשר", "ודם"]) else
  false

theorem textualCase (d h : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 8).take 14 = ["בכל", "יום", "ויום", "משתחוים", "לכם", "ואתם", "מאירים", "בכבודי", "לא", "מחיתם", "בכבוד", "בשר", "ודם", "מחיתם"]) ∧
    (¬ consistent752 d h ↔ d = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

theorem consequence (summons light : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 22).take 8 = ["ובכל", "יום", "ויום", "יורין", "בהן", "חיצין", "וחניתות", "ומאירים"]) ∧
    (summons < light ↔ 1 ≤ light - summons) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheProtestOfTheSunAndMoon
