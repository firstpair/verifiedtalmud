import VerifiedTalmud.Catalog
/-! 45b:22–24. The first flag says the blessing is one’s own, the second that it is “Who builds Jerusalem”. After that blessing answering amen is praiseworthy; after other blessings of one’s own it is reprehensible. Sage 0 is Abaye, 1 Rav Ashi; 1 means aloud and 0 quietly. Abaye answered aloud so that workers would rise, the next blessing not being Torah law; Rav Ashi quietly, so that they would not slight it. -/
namespace Talmud.AmenAfterBuildsJerusalem
open Catalog

def paragraph22 : List String := ["תני", "חדא", "העונה", "אמן", "אחר", "ברכותיו", "הרי", "זה", "משובח", "ותניא", "אידך", "הרי", "זה", "מגונה"]
def paragraph23 : List String := ["לא", "קשיא", "הא", "בבונה", "ירושלים", "הא", "בשאר", "ברכות"]
def paragraph24 : List String := ["אביי", "עני", "ליה", "בקלא", "כי", "היכי", "דלשמעו", "פועלים", "וליקומו", "דהטוב", "והמטיב", "לאו", "דאורייתא", "רב", "אשי", "עני", "ליה", "בלחישא", "כי", "היכי", "דלא", "נזלזלו", "בהטוב", "והמטיב"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev answerAmen (ownBlessing buildsJerusalem : Bool) : Bool := !ownBlessing || buildsJerusalem
abbrev voice (sage : Nat) : Nat := if sage = 0 then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 4 = ["אביי", "עני", "ליה", "בקלא"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 5 = ["רב", "אשי", "עני", "ליה", "בלחישא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 6 = ["הא", "בבונה", "ירושלים", "הא", "בשאר", "ברכות"]) ∧
    (answerAmen true true = true ∧ answerAmen true false = false ∧ answerAmen false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 7 = ["עני", "ליה", "בקלא", "כי", "היכי", "דלשמעו", "פועלים"]) ∧
    (voice 0 = 1 ∧ voice 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmenAfterBuildsJerusalem
