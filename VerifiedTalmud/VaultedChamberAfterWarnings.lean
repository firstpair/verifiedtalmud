import VerifiedTalmud.Catalog
/-! 81b:9–11. The Rabbis place him there at the third, Abba Shaul at the fourth, since for him the third time also needs warning. Ravina, who explains the dispute, is left unnamed because the catalog has more than one Ravina. The first flag says the chamber is the full height of the transgressor, the second that he cannot move in it. Rav Yehuda describes such a chamber; Reish Lakish finds it hinted in “Evil shall kill the wicked.” -/
namespace Talmud.VaultedChamberAfterWarnings
open Catalog

def paragraph9 : List String := ["והדתניא", "התרו", "בו", "ושתק", "התרו", "בו", "והרכין", "ראשו", "פעם", "ראשונה", "ושניה", "מתרין", "בו", "שלישית", "כונסין", "אותו", "לכיפה", "אבא", "שאול", "אומר", "אף", "בשלישית", "מתרין", "בו", "ברביעית", "כונסין", "אותו", "לכיפה"]
def paragraph10 : List String := ["והתם", "מלקות", "ליכא", "במאי", "קמיפלגי", "אמר", "רבינא", "בכיפה", "צריכה", "התראה", "קמיפלגי"]
def paragraph11 : List String := ["ומאי", "כיפה", "אמר", "רב", "יהודה", "מלא", "קומתו", "והיכא", "רמיזא", "אמר", "ריש", "לקיש", "(תהלים", "לד,", "כב)", "תמותת", "רשע", "רעה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev rabbisCount : Nat := 3
abbrev abbaShaulCount : Nat := 4
abbrev chamberSuits (fullHeight cannotMove : Bool) := fullHeight && cannotMove

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 17).take 5 = ["אבא", "שאול", "אומר", "אף", "בשלישית"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 41).take 5 = ["אמר", "רב", "יהודה", "מלא", "קומתו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 48).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 12 = ["שלישית", "כונסין", "אותו", "לכיפה", "אבא", "שאול", "אומר", "אף", "בשלישית", "מתרין", "בו", "ברביעית"]) ∧
    (n ≥ abbaShaulCount → n ≥ rabbisCount ∧ abbaShaulCount = rabbisCount + 1) := by
  refine ⟨by decide, ?_⟩
  unfold abbaShaulCount rabbisCount
  omega

theorem consequence (h m : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 2 = ["מלא", "קומתו"]) ∧
    (chamberSuits h m = true ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

end Talmud.VaultedChamberAfterWarnings
