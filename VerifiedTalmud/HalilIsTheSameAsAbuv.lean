import VerifiedTalmud.Catalog
/-! 10b:10. The first flag marks the instrument called abuv, the second its sweet sound; the name ḥalil comes from ḥali, sweet. Rav Pappa identifies the two names, abuv and ḥalil, with one instrument. -/
namespace Talmud.HalilIsTheSameAsAbuv
open Catalog

def words : List String := ["לא", "היה", "מכה", "באבוב", "של", "נחושת", "וכו':", "פתח", "בחליל", "ומסיים", "באבוב", "א\"ר", "פפא", "היינו", "חליל", "היינו", "אבוב", "ואמאי", "קרי", "ליה", "חליל", "דחלי", "קליה:"]

abbrev calledHalil (isAbuv sweetSound : Bool) := isAbuv && sweetSound
abbrev namesFor (abuvName halilName : Nat) : Nat := abuvName + halilName

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 11).take 3 = ["א\"ר", "פפא", "היינו"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 6 = ["ואמאי", "קרי", "ליה", "חליל", "דחלי", "קליה:"]) ∧
    (calledHalil true true = true ∧ calledHalil false s = false ∧ calledHalil a false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a h : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["היינו", "חליל", "היינו", "אבוב"]) ∧
    (a = 1 → h = 1 → namesFor a h = 2) := by
  refine ⟨by decide, ?_⟩
  unfold namesFor
  omega

end Talmud.HalilIsTheSameAsAbuv
