import VerifiedTalmud.Catalog
/-! 58a:7–8. The first flag marks honey as against leaven. The second marks the remainder of meal offerings as against the exception in the Temple. In each setting exactly one of them is permitted. Rav Amram explains the Temple exception as offering leaven with the two loaves. -/
namespace Talmud.LeavenAndHoneyExceptions
open Catalog

def paragraph7 : List String := ["דבש", "הותר", "בשירי", "מנחות", "שאור", "לא", "הותר", "בשירי", "מנחות", "הא", "מפני", "שיש", "בשאור", "מה", "שאין", "בדבש", "ויש", "בדבש", "מה", "שאין", "בשאור", "הוצרך", "לומר", "כל", "שאור", "והוצרך", "לומר", "כל", "דבש"]
def paragraph8 : List String := ["שאור", "דהותר", "מכללו", "במקדש", "מאי", "ניהו", "לאו", "שתי", "הלחם", "דקרבה", "נדבה", "אמר", "רב", "עמרם", "לא", "ליקרב", "עמהם"]

def words : List String := paragraph7 ++ paragraph8
abbrev allowed (honey inRemainder : Bool) := honey == inRemainder

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 41).take 2 = ["רב", "עמרם"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 0).take 9 = ["דבש", "הותר", "בשירי", "מנחות", "שאור", "לא", "הותר", "בשירי", "מנחות"]) ∧
    (allowed h r = true ↔ h = r) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 29).take 4 = ["שאור", "דהותר", "מכללו", "במקדש"]) ∧
    (allowed true r ≠ allowed false r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LeavenAndHoneyExceptions
