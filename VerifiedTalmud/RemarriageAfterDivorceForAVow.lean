import VerifiedTalmud.Catalog
/-! 45b:13–15. The first flag selects Rabbi Yehuda’s view, the second says the public knew of the vow. The first Tanna forbids remarriage; Rabbi Yehuda permits it when the vow was not publicly known. The flags record that he vowed to divorce her and that he did. Since the divorce fulfilled his own vow, the Sages permitted him to take her back, for the betterment of the world. -/
namespace Talmud.RemarriageAfterDivorceForAVow
open Catalog

def paragraph13 : List String := ["מתני׳", "המוציא", "את", "אשתו", "משום", "שם", "רע", "לא", "יחזיר", "משום", "נדר", "לא", "יחזיר", "רבי", "יהודה", "אומר", "כל", "נדר", "שידעו", "בו", "רבים", "לא", "יחזיר", "ושלא", "ידעו", "בו", "רבים", "יחזיר"]
def paragraph14 : List String := ["ר\"מ", "אומר", "כל", "נדר", "שצריך", "חקירת", "חכם", "לא", "יחזיר", "ושאינו", "צריך", "חקירת", "חכם", "יחזיר", "א\"ר", "אלעזר", "לא", "אסרו", "זה", "אלא", "מפני", "זה"]
def paragraph15 : List String := ["אמר", "ר'", "יוסי", "בר'", "יהודה", "מעשה", "בצידן", "באחד", "שאמר", "לאשתו", "קונם", "אם", "איני", "מגרשיך", "וגרשה", "והתירו", "לו", "חכמים", "שיחזירנה", "מפני", "תיקון", "העולם:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev remarryAllowed (yehudahView knownToMany : Bool) := yehudahView && !knownToMany
abbrev sidonRelease (vowedToDivorce divorced : Bool) := vowedToDivorce && divorced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 5 = ["רבי", "יהודה", "אומר", "כל", "נדר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 50).take 5 = ["אמר", "ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (y k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 16).take 12 = ["כל", "נדר", "שידעו", "בו", "רבים", "לא", "יחזיר", "ושלא", "ידעו", "בו", "רבים", "יחזיר"]) ∧
    (remarryAllowed y k = true ↔ y = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases k <;> decide

theorem consequence (v d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 65).take 4 = ["והתירו", "לו", "חכמים", "שיחזירנה"]) ∧
    (sidonRelease v d = true ↔ v = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases d <;> decide

end Talmud.RemarriageAfterDivorceForAVow
