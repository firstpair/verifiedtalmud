import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 143a:9–10. The flag marks the one fit for him. Rav Huna bar Avya, who saw the objection in a dream, has no catalog entry. Rabbi reads the verse as giving half to Aaron and half to his sons together. -/
namespace Talmud.HalfForAaron
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "היינו", "דחזאי", "רב", "הונא", "בר", "אויא", "בחלמא", "דמותיב", "רב", "אויא", "תיובתא", "לאו", "מי", "אוקימנא", "דאמר", "הראויה", "מכם", "לביאה", "תתקדש", "לי"]
def paragraph10 : List String := ["ההוא", "דאמר", "לה", "לדביתהו", "נכסיי", "ליך", "ולבניך", "אמר", "רב", "יוסף", "קנתה", "מחצה", "ואמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "רבי", "אומר", "(ויקרא", "כד,", "ט)", "והיתה", "לאהרן", "ולבניו", "מחצה", "לאהרן", "מחצה", "לבניו"]

def words : List String := paragraph9 ++ paragraph10
abbrev betrothed (fit : Bool) := fit

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 9).take 3 = ["דמותיב", "רב", "אויא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 2 = ["רב", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 41).take 2 = ["רבי", "אומר"]) else
  if p = «aaron» then decide ((words.drop 47).take 1 = ["לאהרן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 17).take 5 = ["הראויה", "מכם", "לביאה", "תתקדש", "לי"]) ∧
    (betrothed f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w c : Nat) :
    (inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 49).take 4 = ["מחצה", "לאהרן", "מחצה", "לבניו"]) ∧
    (w + c = 2 * w → w = c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfForAaron
