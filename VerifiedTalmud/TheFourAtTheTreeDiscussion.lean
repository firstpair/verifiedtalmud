import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32b:4. Read the first three names together, then add Rav Naḥman, seated beside them. The plural speech that follows does not identify one of the four as the sole questioner. Translate the stated upward extent into membership at every height above the floor. Compare the two sides of the ten-handbreadth boundary, holding the horizontal location fixed. -/
namespace Talmud.TheFourAtTheTreeDiscussion
open Catalog

def words : List String := ["גמ׳", "יתיב", "רבי", "חייא", "בר", "אבא", "ורבי", "אסי", "ורבא", "בר", "נתן", "ויתיב", "רב", "נחמן", "גבייהו", "ויתבי", "וקאמרי", "האי", "אילן", "דקאי", "היכא", "אילימא", "דקאי", "ברשות", "היחיד", "מה", "לי", "למעלה", "מה", "לי", "למטה", "רשות", "היחיד", "עולה", "עד", "לרקיע"]


def firstThree := [«rabbi-chiyya-b-abba»,«rabbi-assi»,«rava-bar-natan-eruvin»]
def group := firstThree ++ [«rav-nachman-b-yaakov»]
def inside (floor height : Nat) := floor ≤ height

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-assi» then decide ((words.drop 6).take 2 = ["ורבי", "אסי"]) else
  if p = «rava-bar-natan-eruvin» then decide ((words.drop 8).take 3 = ["ורבא", "בר", "נתן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 11).take 4 = ["ויתיב", "רב", "נחמן", "גבייהו"]) else
  false

theorem seating :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rava-bar-natan-eruvin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 14 = ["יתיב", "רבי", "חייא", "בר", "אבא", "ורבי", "אסי", "ורבא", "בר", "נתן", "ויתיב", "רב", "נחמן", "גבייהו"]) ∧
    (group.Nodup ∧ firstThree.length = 3 ∧ group.drop 3 = [«rav-nachman-b-yaakov»] ∧ firstThree.getLast? = some «rava-bar-natan-eruvin») := by
  refine ⟨by decide, ?_⟩
  decide

theorem heightCannotExplainIt (a b f : Nat) :
    ((words.drop 21).take 15 = ["אילימא", "דקאי", "ברשות", "היחיד", "מה", "לי", "למעלה", "מה", "לי", "למטה", "רשות", "היחיד", "עולה", "עד", "לרקיע"]) ∧
    (a < 10 → 10 ≤ b → inside f (f+a) ∧ inside f (f+b) ∧ f+a < f+b) := by
  refine ⟨by decide, ?_⟩
  unfold inside
  omega

end Talmud.TheFourAtTheTreeDiscussion
