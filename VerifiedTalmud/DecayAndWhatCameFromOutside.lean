import VerifiedTalmud.Catalog
/-! 51b:2–3. The flag records whether it came from outside. Rav Huna bar Manoaḥ, who asks the third question, has no catalog entry. Count the palm water, the depilatory and the boiling in the waters of Tiberias. Rav Shmuel bar Aḥa, who raises the difficulty, has no catalog entry. -/
namespace Talmud.DecayAndWhatCameFromOutside
open Catalog

def paragraph2 : List String := ["בעי", "רב", "פפא", "פירשה", "מהו", "כיון", "דלא", "מקיימא", "בדלא", "אכלה", "חיותא", "הוא", "או", "דלמא", "הא", "נמי", "מעלמא", "אתי", "בעי", "רב", "אחא", "בריה", "דרב", "איקא", "עורו", "מהו", "בעי", "רב", "הונא", "בר", "מנוח", "כיחו", "וניעו", "מהו"]
def paragraph3 : List String := ["א\"ל", "רב", "שמואל", "בר", "אחא", "לרב", "פפא", "ואי", "ס\"ד", "כל", "הני", "דקאמר", "הוי", "גלגלין", "רקב", "דמטמא", "היכי", "משכחת", "לה", "דאשקייה", "מי", "דקלים", "וסכיא", "נשא", "ושלקו", "במי", "טבריא"]

def words : List String := paragraph2 ++ paragraph3
abbrev partOfBody (cameFromOutside : Bool) := !cameFromOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בעי", "רב", "פפא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 19).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 12).take 6 = ["או", "דלמא", "הא", "נמי", "מעלמא", "אתי"]) ∧
    (partOfBody o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 53).take 8 = ["דאשקייה", "מי", "דקלים", "וסכיא", "נשא", "ושלקו", "במי", "טבריא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DecayAndWhatCameFromOutside
