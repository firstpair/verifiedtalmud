import VerifiedTalmud.Catalog
/-! 47b:10–11. Words 0 she’era, 1 kesuta, 2 onata; meanings 0 food, 1 clothing, 2 conjugal rights. The first tanna reads each plainly; the reading Rabbi Elazar gives swaps she’era and onata (he is not modelled as a person). On the second reading she’era is conjugal rights and onata is food; both readings take sustenance from the verse, so it is a Torah duty, as Rava says. -/
namespace Talmud.SheerahIsFoodOrConjugalRights
open Catalog

def paragraph10 : List String := ["אמר", "רבא", "האי", "תנא", "סבר", "מזונות", "מדאורייתא", "דתניא", "(שמות", "כא,", "י)", "שארה", "אלו", "מזונות", "וכן", "הוא", "אומר", "(מיכה", "ג,", "ג)", "ואשר", "אכלו", "שאר", "עמי", "כסותה", "כמשמעו", "עונתה", "זו", "עונה", "האמורה", "בתורה", "וכן", "הוא", "אומר", "(בראשית", "לא,", "נ)", "אם", "תענה", "את", "בנותי"]
def paragraph11 : List String := ["רבי", "אלעזר", "אומר", "שארה", "זו", "עונה", "וכן", "הוא", "אומר", "(ויקרא", "יח,", "ו)", "איש", "איש", "אל", "כל", "שאר", "בשרו", "לא", "תקרבו", "לגלות", "ערוה", "כסותה", "כמשמעו", "עונתה", "אלו", "מזונות", "וכן", "הוא", "אומר", "(דברים", "ח,", "ג)", "ויענך", "וירעיבך"]

def words : List String := paragraph10 ++ paragraph11
abbrev meaning (word : Nat) (elazarView : Bool) : Nat := if elazarView then (if word = 0 then 2 else if word = 2 then 0 else word) else word
abbrev foodByTorah (someWordIsFood : Bool) (verseSource : Bool) : Bool := someWordIsFood && verseSource

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["שארה", "אלו", "מזונות", "וכן", "הוא", "אומר"]) ∧
    (meaning 0 false = 0 ∧ meaning 2 false = 2 ∧ meaning 1 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 44).take 6 = ["שארה", "זו", "עונה", "וכן", "הוא", "אומר"]) ∧
    (meaning 0 true = 2 ∧ meaning 2 true = 0 ∧ meaning 1 true = 1 ∧ foodByTorah true true = true ∧ foodByTorah true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheerahIsFoodOrConjugalRights
