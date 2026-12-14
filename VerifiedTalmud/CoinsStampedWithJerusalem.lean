import VerifiedTalmud.Catalog
/-! 50a:10. The flags mark the stamp of Jerusalem and a verse found to permit them. Abaye says these coins bore the image of Jerusalem, so the Sages wished to hide them away. The flags are as before. A verse, “robbers shall enter into it and profane it”, shows the city’s sanctity can be lost, so the coins are permitted. -/
namespace Talmud.CoinsStampedWithJerusalem
open Catalog

def words : List String := ["וירושלים", "הויא", "רובא", "דעלמא", "אלא", "אמר", "אביי", "בקשו", "לגנוז", "דינרא", "הדריינא", "טירייאנא", "שייאפא", "מפני", "טבעה", "של", "ירושלים", "עד", "שמצאו", "לה", "מקרא", "מן", "התורה", "שהוא", "מותר", "שנאמר", "ובאו", "בה", "פריצים", "וחללוה"]

abbrev permitted (jerusalemStamp verseFound : Bool) : Bool := !jerusalemStamp || verseFound

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 3 = ["אלא", "אמר", "אביי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["בקשו", "לגנוז", "דינרא", "הדריינא"]) ∧
    (permitted true false = false ∧ permitted false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 8 = ["עד", "שמצאו", "לה", "מקרא", "מן", "התורה", "שהוא", "מותר"]) ∧
    (permitted s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CoinsStampedWithJerusalem
