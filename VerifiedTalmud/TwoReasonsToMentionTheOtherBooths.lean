import VerifiedTalmud.Catalog
/-! 8b:8, 8b:9–10. Fix compliance with the other roofing rules. Rav Ḥisda’s condition concerns purpose for shade and still applies when the broader phrase includes a group left off the short list. One list stresses permanence and the other persons under the obligation. Compare these criteria before both texts extend their lists to include the other group. -/
namespace Talmud.TwoReasonsToMentionTheOtherBooths
open Catalog

def paragraph8 : List String := ["מכל", "מקום", "לאתויי", "מאי", "לאתויי", "סוכת", "גנב\"ך"]
def paragraph9 : List String := ["האי", "תנא", "דגנב\"ך", "אלימא", "ליה", "גנב\"ך", "משום", "דקביעי", "וקא", "תנא", "מכל", "מקום", "לאתויי", "רקב\"ש", "דלא", "קביעי"]
def paragraph10 : List String := ["והאי", "תנא", "דרקב\"ש", "אלימא", "ליה", "רקב\"ש", "דבני", "חיובא", "נינהו", "ותנא", "מ\"מ", "לאתויי", "גנב\"ך", "דלאו", "בני", "חיובא", "נינהו:"]
def context8bp5 : List String := ["מאי", "כהלכתה", "אמר", "רב", "חסדא", "והוא", "שעשאה", "לצל", "סוכה"]
def context8bp7 : List String := ["מאי", "כהלכתה", "אמר", "רב", "חסדא", "והוא", "שעשאה", "לצל", "סוכה"]
def context8bp6 : List String := ["מכל", "מקום", "לאתויי", "מאי", "לאתויי", "סוכת", "רקב\"ש", "דתנו", "רבנן", "סוכת", "רקב\"ש", "סוכת", "רועים", "סוכת", "קייצים", "סוכת", "בורגנין", "סוכת", "שומרי", "פירות", "סוכה", "מכל", "מקום", "כשרה", "ובלבד", "שתהא", "מסוככת", "כהלכתה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10

def covers (extendsList stable shade : Bool) := shade && (stable || extendsList)
def prefers (stability permanent obligated : Bool) := if stability then permanent else obligated

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context8bp5.drop 2).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem shadeRequirement (listed shade : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context8bp7.drop 5).take 4 = ["והוא", "שעשאה", "לצל", "סוכה"] ∧
     (context8bp6.drop 20).take 8 = ["סוכה", "מכל", "מקום", "כשרה", "ובלבד", "שתהא", "מסוככת", "כהלכתה"] ∧
     (words.drop 0).take 7 = ["מכל", "מקום", "לאתויי", "מאי", "לאתויי", "סוכת", "גנב\"ך"]) ∧
    (covers true listed shade = shade ∧ (covers true listed shade ≠ covers false listed shade ↔ shade = true ∧ listed = false)) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> cases shade <;> decide

theorem oppositePriorities (p o : Bool) :
    ((words.drop 13).take 2 = ["משום", "דקביעי"] ∧
     (words.drop 29).take 3 = ["דבני", "חיובא", "נינהו"]) ∧
    (prefers true p o ≠ prefers false p o ↔ p ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.TwoReasonsToMentionTheOtherBooths
