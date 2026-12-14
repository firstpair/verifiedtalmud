import VerifiedTalmud.Catalog
/-! 114b:11–12. The flags record peace between the couple and peace in the world. Both must hold. She is believed only if she comes weeping with torn clothes. The Sages answered that either way she may remarry. -/
namespace Talmud.WifeReportsHusbandsDeath
open Catalog

def paragraph11 : List String := ["מתני׳", "האשה", "שהלכה", "היא", "ובעלה", "למדינת", "הים", "שלום", "בינו", "לבינה", "ושלום", "בעולם", "ובאה", "ואמרה", "מת", "בעלי", "תנשא", "מת", "בעלי", "תתייבם"]
def paragraph12 : List String := ["שלום", "בינו", "לבינה", "ומלחמה", "בעולם", "קטטה", "בינו", "לבינה", "ושלום", "בעולם", "ובאתה", "ואמרה", "מת", "בעלי", "אינה", "נאמנת", "רבי", "יהודה", "אומר", "לעולם", "אינה", "נאמנת", "אלא", "אם", "כן", "באתה", "בוכה", "ובגדיה", "קרועין", "אמרו", "לו", "אחת", "זו", "ואחת", "זו", "תנשא:"]

def words : List String := paragraph11 ++ paragraph12
abbrev believed (peaceBetween peaceInWorld : Bool) := peaceBetween && peaceInWorld
abbrev yehudaBelieves (weeping clothesTorn : Bool) := weeping && clothesTorn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 4 = ["רבי", "יהודה", "אומר", "לעולם"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 10 = ["שלום", "בינו", "לבינה", "ושלום", "בעולם", "ובאה", "ואמרה", "מת", "בעלי", "תנשא"]) ∧
    (believed true true = true ∧ (believed b w = true → b = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (w t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 10 = ["לעולם", "אינה", "נאמנת", "אלא", "אם", "כן", "באתה", "בוכה", "ובגדיה", "קרועין"]) ∧
    (yehudaBelieves w t = true ↔ w = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

end Talmud.WifeReportsHusbandsDeath
