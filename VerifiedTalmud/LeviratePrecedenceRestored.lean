import VerifiedTalmud.Catalog
/-! 39b:14–16. The flags mark that men intend the mitzva and that the rule was reverted. At first levirate marriage came first; now that men do not intend the mitzva, ḥalitza comes first. Same flags. Rami bar Ḥama in Rabbi Yitzḥak’s name: they reverted and said levirate marriage comes first; Rav Naḥman bar Yitzḥak: the generations improved. -/
namespace Talmud.LeviratePrecedenceRestored
open Catalog

def paragraph14 : List String := ["בראשונה", "שהיו", "מתכוונין", "לשם", "מצוה", "מצות", "יבום", "קודמת", "למצות", "חליצה", "ועכשיו", "שאין", "מתכוונין", "לשם", "מצוה", "אמרו", "מצות", "חליצה", "קודמת", "למצות", "יבום"]
def paragraph15 : List String := ["אמר", "רמי", "בר", "חמא", "א\"ר", "יצחק", "חזרו", "לומר", "מצות", "יבום", "קודמת", "למצות", "חליצה", "א\"ל", "רב", "נחמן", "בר", "יצחק", "אכשור", "דרי"]
def paragraph16 : List String := ["מעיקרא", "סברי", "לה", "כאבא", "שאול", "ולבסוף", "סברי", "לה", "כרבנן"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev yibumFirst (intendMitzva reverted : Bool) : Bool := intendMitzva || reverted

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 22).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 26).take 1 = ["יצחק"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 35).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 11 = ["ועכשיו", "שאין", "מתכוונין", "לשם", "מצוה", "אמרו", "מצות", "חליצה", "קודמת", "למצות", "יבום"]) ∧
    (yibumFirst i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 27).take 7 = ["חזרו", "לומר", "מצות", "יבום", "קודמת", "למצות", "חליצה"]) ∧
    (yibumFirst i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LeviratePrecedenceRestored
