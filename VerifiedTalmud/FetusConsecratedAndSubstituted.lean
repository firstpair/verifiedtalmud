import VerifiedTalmud.Catalog
/-! 10a:11–12. The flags record whether a non-sacred limb is substituted for a whole consecrated animal and whether a whole animal is substituted for a consecrated limb. Rabbi Yosei allows the first only, since a consecrated leg makes the whole animal consecrated. The flags record whether the ruling follows Rabbi Yoḥanan, for whom sanctity takes effect on fetuses, and whether the animal is the offspring. Bar Padda denies that sanctity takes effect on a fetus, so on his view only the mother serves. -/
namespace Talmud.FetusConsecratedAndSubstituted
open Catalog

def paragraph11 : List String := ["רבי", "יוסי", "אומר", "ממירין", "אברים", "בשלימים", "אבל", "לא", "שלימים", "בהן", "א\"ר", "יוסי", "והלא", "במוקדשין", "האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה", "אף", "כשיאמר", "רגלה", "של", "זו", "תחת", "זו", "תהא", "כולה", "תמורה", "תחתיה"]
def paragraph12 : List String := ["גמ׳", "אתמר", "בר", "פדא", "אמר", "אין", "קדושה", "חלה", "על", "עוברין", "ורבי", "יוחנן", "אמר", "קדושה", "חלה", "על", "עוברין", "ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "רבי", "יוחנן", "הקדיש", "חטאת", "מעוברת", "וילדה", "רצה", "בה", "מתכפר", "רצה", "בוולדה", "מתכפר"]

def words : List String := paragraph11 ++ paragraph12
abbrev yoseiSubstitutes (limbForWhole wholeForLimb : Bool) := limbForWhole && !wholeForLimb
abbrev atonesWith (yochananView isOffspring : Bool) := !isOffspring || yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «bar-padda» then decide ((words.drop 34).take 2 = ["בר", "פדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «bar-padda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["ממירין", "אברים", "בשלימים", "אבל", "לא", "שלימים", "בהן"]) ∧
    (yoseiSubstitutes l w = true ↔ l = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «bar-padda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 60).take 6 = ["רצה", "בה", "מתכפר", "רצה", "בוולדה", "מתכפר"]) ∧
    (atonesWith true o = true ∧ atonesWith false o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FetusConsecratedAndSubstituted
