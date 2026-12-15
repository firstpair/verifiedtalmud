import VerifiedTalmud.Catalog
/-! 38b:9. Parsley, flax and fenugreek seeds are soaked together; each kind counts once, three in all. Rav Ashi reports that Rabbi Ḥanina dismissed it as mere words. The flags mark that the account was dismissed and that it was tested; a dismissed account is unreliable. Rabbi Ḥanina is not named because the catalog does not settle which Rabbi Ḥanina spoke to Rav Ashi. -/
namespace Talmud.SproutsInTheBathhouse
open Catalog

def words : List String := ["מייתו", "ביזרא", "דכרפסא", "וביזרא", "דכיתנא", "וביזרא", "דשבלילתא", "ותרו", "להו", "בהדי", "הדדי", "בפשורי", "ושבקו", "ליה", "עד", "דמקבל", "ומייתי", "חצבי", "חדתי", "ומלו", "להו", "מיא", "ותרו", "בהו", "גרגישתא", "ומדבקין", "ביה", "ועיילין", "לבי", "בני", "אדנפקו", "מלבלבי", "ואכלי", "מינייהו", "וקיירי", "מבינתא", "דרישייהו", "עד", "טופרא", "דכרעייהו", "אמר", "רב", "אשי", "אמר", "לי", "רבי", "חנינא", "מילין", "ואמרי", "לה", "במילין"]

abbrev seeds (a b c : Nat) : Nat := a + b + c
abbrev reliable (dismissed tested : Bool) : Bool := !dismissed && tested
abbrev reporter : Person := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 41).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 6 = ["ביזרא", "דכרפסא", "וביזרא", "דכיתנא", "וביזרא", "דשבלילתא"]) ∧
    (a = 1 → b = 1 → c = 1 → seeds a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold seeds
  omega

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 40).take 8 = ["אמר", "רב", "אשי", "אמר", "לי", "רבי", "חנינא", "מילין"]) ∧
    (reporter = «rav-ashi» ∧ reliable true true = false ∧ reliable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SproutsInTheBathhouse
