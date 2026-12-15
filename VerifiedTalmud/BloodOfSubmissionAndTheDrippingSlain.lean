import VerifiedTalmud.Catalog
/-! 71a:18–19. A slain person from whom a quarter-log of blood came out in life and after death and had not yet stopped. quarterLog counts quarter-logs of blood. The drop of death is mixed into it; the Sages declare it pure. The first flag is that Rabbi Yehuda’s view is followed; the second that the drop of death is mixed in. -/
namespace Talmud.BloodOfSubmissionAndTheDrippingSlain
open Catalog

def paragraph18 : List String := ["אלא", "איזהו", "דם", "תבוסה", "הרוג", "שיצא", "הימנו", "רביעית", "דם", "בחייו", "ובמותו", "ועדיין", "לא", "פסק", "ספק", "רובו", "בחייו", "ומיעוטו", "במותו", "ספק", "מיעוטו", "בחייו", "ורובו", "במותו", "זהו", "דם", "תבוסה"]
def paragraph19 : List String := ["רבי", "יהודה", "אומר", "הרוג", "שיצא", "ממנו", "רביעית", "דם", "והיה", "מוטל", "במטה", "ודמו", "מטפטף", "לגומא", "טמא", "מפני", "שהטפה", "של", "מיתה", "מעורבת", "בו", "וחכמים", "מטהרין", "מפני"]

def words : List String := paragraph18 ++ paragraph19
abbrev submission (quarterLog : Nat) (stillFlowing : Bool) : Bool := decide (1 ≤ quarterLog) && stillFlowing
abbrev dripImpure (yehuda deathDropMixed : Bool) : Bool := yehuda && deathDropMixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (q : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 10 = ["הרוג", "שיצא", "הימנו", "רביעית", "דם", "בחייו", "ובמותו", "ועדיין", "לא", "פסק"]) ∧
    (submission (1 + q) true = true ∧ submission 0 f = false ∧ submission q false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [submission]

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 7 = ["טמא", "מפני", "שהטפה", "של", "מיתה", "מעורבת", "בו"]) ∧
    (dripImpure true true = true ∧ dripImpure false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BloodOfSubmissionAndTheDrippingSlain
