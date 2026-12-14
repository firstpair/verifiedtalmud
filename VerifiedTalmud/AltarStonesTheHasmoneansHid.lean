import VerifiedTalmud.Catalog
/-! 52b:8–9. The first flag marks that the stones, used for idolatry as Rav Sheshet explains, were sequestered; the second marks a prior profanation of the altar. The verse teaches that the intruders profaned the altar before its stones were worshipped, so the case proves nothing for ordinary Temple items. -/
namespace Talmud.AltarStonesTheHasmoneansHid
open Catalog

def paragraph8 : List String := ["לימא", "מסייע", "ליה", "מזרחית", "צפונית", "בה", "גנזו", "בית", "חשמונאי", "את", "אבני", "המזבח", "ששקצו", "אנשי", "יון", "ואמר", "רב", "ששת", "ששקצו", "לעבודת", "כוכבים"]
def paragraph9 : List String := ["אמר", "רב", "פפא", "התם", "קרא", "אשכח", "ודרש", "דכתיב", "(יחזקאל", "ז,", "כב)", "ובאו", "בה", "פריצים", "וחללוה"]

def words : List String := paragraph8 ++ paragraph9
abbrev supportsRabbi (sequestered profanedByEntry : Bool) := sequestered && !profanedByEntry

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 15).take 3 = ["ואמר", "רב", "ששת"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 6 = ["גנזו", "בית", "חשמונאי", "את", "אבני", "המזבח"]) ∧
    (supportsRabbi true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 32).take 4 = ["ובאו", "בה", "פריצים", "וחללוה"]) ∧
    (supportsRabbi s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AltarStonesTheHasmoneansHid
