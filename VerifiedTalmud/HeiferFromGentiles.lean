import VerifiedTalmud.Catalog
/-! 23a:5. A true flag means the view suspects the animal was used for bestiality. He assigns the two teachings to different authors, so differing rulings do not conflict. -/
namespace Talmud.HeiferFromGentiles
open Catalog

def words : List String := ["רבי", "פדת", "אמר", "לא", "קשיא", "הא", "רבי", "אליעזר", "הא", "רבנן", "דתנן", "גבי", "פרת", "חטאת", "ר'", "אליעזר", "אומר", "אינה", "נקחת", "מן", "העובדי", "כוכבים", "וחכמים", "מתירין", "מאי", "לאו", "בהא", "קמיפלגי", "דר\"א", "סבר", "חיישינן", "לרביעה", "ורבנן", "סברי", "לא", "חיישינן", "לרביעה"]

abbrev mayBuy (suspects : Bool) := !suspects
abbrev conflict (sameAuthor : Bool) (first second : Bool) := sameAuthor && (first != second)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pedat» then decide ((words.drop 0).take 2 = ["רבי", "פדת"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 7 = ["אינה", "נקחת", "מן", "העובדי", "כוכבים", "וחכמים", "מתירין"]) ∧
    (mayBuy s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 5 = ["הא", "רבי", "אליעזר", "הא", "רבנן"]) ∧
    (conflict false a b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HeiferFromGentiles
