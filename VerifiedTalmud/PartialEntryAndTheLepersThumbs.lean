import VerifiedTalmud.Catalog
/-! 31a:2. The leper’s thumbs prove it: inserting them is partial entry, and it requires immersion. The leper immerses and stands at the Nicanor Gate before putting in his thumbs; with no entry at all no immersion is needed. -/
namespace Talmud.PartialEntryAndTheLepersThumbs
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "ביאה", "במקצת", "שמה", "ביאה", "או", "לא", "א\"ל", "בהונות", "יוכיחו", "שהן", "ביאה", "במקצת", "ותניא", "מצורע", "טובל", "ועומד", "בשער", "ניקנור", "איבעיא", "להו", "מהו", "שיעשה", "סכין", "ארוכה", "וישחוט"]

abbrev requiresImmersion (fullEntry partialEntry : Bool) : Bool := fullEntry || partialEntry

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 5 = ["בהונות", "יוכיחו", "שהן", "ביאה", "במקצת"]) ∧
    (requiresImmersion f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 5 = ["מצורע", "טובל", "ועומד", "בשער", "ניקנור"]) ∧
    (requiresImmersion false true = true ∧ requiresImmersion false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartialEntryAndTheLepersThumbs
