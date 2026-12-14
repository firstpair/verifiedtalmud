import VerifiedTalmud.Catalog
/-! 84b:5–6. The first flag is a fixed ladder; the second says that the roof needs one. A temporary ladder counts as none. The Gemara’s reason is that the roof and the public domain lie within ten handbreadths of each other; Rav Pappa’s is that the public rests hats and shawls on the roof. Either one requires the ladder. -/
namespace Talmud.FixedLadderAndTheHatsOnTheRoof
open Catalog

def paragraph5 : List String := ["כי", "הא", "דאמר", "רב", "נחמן", "אמר", "שמואל", "גג", "הסמוך", "לרה\"ר", "צריך", "סולם", "קבוע", "להתירו", "סולם", "קבוע", "אין", "סולם", "עראי", "לא", "מ\"ט", "לאו", "משום", "דכיון", "דבתוך", "עשרה", "דהדדי", "קיימי", "אסרן", "אהדדי"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "פפא", "ודילמא", "כשרבים", "מכתפין", "עליו", "בכומתא", "וסודרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev roofPermitted (fixedLadder needsLadder : Bool) := fixedLadder || !needsLadder
abbrev needsLadder (withinTen publicRests : Bool) := withinTen || publicRests

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 32).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["סולם", "קבוע", "אין", "סולם", "עראי", "לא"]) ∧
    (roofPermitted f n = false ↔ (f = false ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 34).take 6 = ["ודילמא", "כשרבים", "מכתפין", "עליו", "בכומתא", "וסודרא"]) ∧
    (needsLadder false true = true ∧ needsLadder true false = true ∧ roofPermitted false (needsLadder false true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedLadderAndTheHatsOnTheRoof
