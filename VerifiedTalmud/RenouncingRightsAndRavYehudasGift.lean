import VerifiedTalmud.Catalog
/-! 64b:15–16. The first flag marks a Jew who renounces, the second a lease. A Jew may simply say “my rights are acquired by you”; with a gentile it works only by leasing. Rav Yehuda sent a gift to a gentile on his festival; the Gemara continues that he knew the man did not worship idols. The first flag marks that knowledge, the second the festival day. -/
namespace Talmud.RenouncingRightsAndRavYehudasGift
open Catalog

def paragraph15 : List String := ["ובעובד", "כוכבים", "עד", "שישכור", "כיצד", "אומר", "לו", "רשותי", "קנויה", "לך", "רשותי", "מבוטלת", "לך", "קנה", "ואין", "צריך", "לזכות"]
def paragraph16 : List String := ["רב", "יהודה", "שדר", "ליה", "קורבנא"]

def words : List String := paragraph15 ++ paragraph16
abbrev renunciationWorks (byJew leased : Bool) : Bool := byJew || leased
abbrev mayGiveGift (knownNotToWorship festival : Bool) : Bool := knownNotToWorship || !festival
abbrev sender : Person := «rav-yehudah-b-yechezkel»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 6 = ["רשותי", "קנויה", "לך", "רשותי", "מבוטלת", "לך"]) ∧
    (renunciationWorks true l = true ∧ renunciationWorks false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 5 = ["רב", "יהודה", "שדר", "ליה", "קורבנא"]) ∧
    (sender = «rav-yehudah-b-yechezkel» ∧ mayGiveGift true true = true ∧ mayGiveGift false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenouncingRightsAndRavYehudasGift
