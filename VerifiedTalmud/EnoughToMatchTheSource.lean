import VerifiedTalmud.Catalog
/-! 18b:2–4. Give each case a degree of stringency. The a fortiori argument passes the leniency from liquid to food. -/
namespace Talmud.EnoughToMatchTheSource
open Catalog

def paragraph2 : List String := ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]
def paragraph3 : List String := ["יטמא", "דרישא", "היכי", "דריש", "מכל", "האוכל", "אשר", "יאכל", "אשר", "יבא", "עליו", "מים", "יטמא", "יטמא", "לטמא", "את", "המשקין", "אתה", "אומר", "לטמא", "את", "המשקין", "או", "אינו", "אלא", "לטמא", "את", "הכלי"]
def paragraph4 : List String := ["אמרת", "ק\"ו", "ומה", "משקה", "שמטמא", "אוכל", "אינו", "מטמא", "כלי", "אוכל", "שאין", "מטמא", "אוכל", "אינו", "דין", "שלא", "יטמא", "כלי", "הא", "מה", "אני", "מקיים", "יטמא", "לטמא", "את", "המשקין", "שהן", "עלולין", "לקבל", "טומאה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev foodDefilesVessel (liquidDefilesVessel : Bool) := liquidDefilesVessel

theorem textualCase (derived source : Nat) :
    ((words.drop 0).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (derived ≤ source → source = 1 → derived ≤ 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    ((words.drop 36).take 7 = ["ומה", "משקה", "שמטמא", "אוכל", "אינו", "מטמא", "כלי"]) ∧
    (l = false → foodDefilesVessel l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.EnoughToMatchTheSource
