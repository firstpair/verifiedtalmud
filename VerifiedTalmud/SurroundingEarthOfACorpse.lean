import VerifiedTalmud.Catalog
/-! 65a:6–7. “Carry me out of Egypt”: take what is with me; removal includes both the corpse and the earth around it. Loose earth, and three fingerbreadths of virgin soil beneath it; the explanation is in the name of Rabbi Elazar son of Rabbi Tzadok, left unnamed because the catalog cannot yet tell its two entries for him apart. -/
namespace Talmud.SurroundingEarthOfACorpse
open Catalog

def paragraph6 : List String := ["נוטלן", "ואת", "תפוסתן:", "היכי", "דמי", "תפוסה", "אמר", "רב", "יהודה", "אמר", "קרא", "(בראשית", "מז,", "ל)", "ונשאתני", "ממצרים", "טול", "עמי"]
def paragraph7 : List String := ["וכמה", "שיעור", "תפוסה", "פירש", "רבי", "אלעזר", "(ברבי", "צדוק)", "נוטל", "עפר", "תיחוח", "וחופר", "בבתולה", "ג'", "אצבעות"]

def words : List String := paragraph6 ++ paragraph7
abbrev removes (corpse surroundingEarth : Bool) : Bool := corpse && surroundingEarth
abbrev virginDepth : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 4 = ["ונשאתני", "ממצרים", "טול", "עמי"]) ∧
    (removes true s = s ∧ removes false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 2 = ["וחופר", "בבתולה"]) ∧
    (virginDepth = 3 ∧ (d < virginDepth → d + 1 ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  unfold virginDepth
  omega

end Talmud.SurroundingEarthOfACorpse
