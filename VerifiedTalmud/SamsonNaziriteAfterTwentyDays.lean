import VerifiedTalmud.Catalog
/-! 14a:2–3. He vows naziriteship after twenty days, and also a permanent or ordinary naziriteship from now; the later term begins on day twenty-one. A naziriteship like Samson’s, which cannot be released; the next case is one who vows like Moses on the seventh of Adar. Anyone the model marks as the model of that naziriteship is Samson. -/
namespace Talmud.SamsonNaziriteAfterTwentyDays
open Catalog

def paragraph2 : List String := ["ואת\"ל", "חיילי", "אמר", "הריני", "נזיר", "לאחר", "כ'", "יום", "ומעכשיו", "נזיר", "עולם", "מהו", "מי", "חיילא", "עליה", "או", "לא"]
def paragraph3 : List String := ["את\"ל", "הכא", "כיון", "דאפשר", "לאיתשולי", "חיילא", "אמר", "הריני", "נזיר", "שמשון", "לאחר", "עשרים", "יום", "ומעכשיו", "נזיר", "סתם", "מהו", "הכא", "לא", "אפשר", "לאיתשולי", "מי", "חיילא", "או", "לא", "אמר", "כמשה", "בשבעה", "באדר", "מאי"]

def words : List String := paragraph2 ++ paragraph3
abbrev startDay (delay : Nat) : Nat := delay + 1
abbrev samsonNazirite (p : Person) : Bool := decide (p = «samson»)

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 25).take 2 = ["נזיר", "שמשון"]) else
  if p = «moses» then decide ((words.drop 43).take 1 = ["כמשה"]) else
  false

theorem textualCase  :
    (inPassage «samson» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 5 = ["הריני", "נזיר", "לאחר", "כ'", "יום"]) ∧
    (startDay 20 = 21 ∧ startDay 20 > 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «samson» = true ∧
     inPassage «moses» = true ∧
     (words.drop 24).take 6 = ["הריני", "נזיר", "שמשון", "לאחר", "עשרים", "יום"]) ∧
    (∀ p : Person, samsonNazirite p = true → p = «samson») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.SamsonNaziriteAfterTwentyDays
