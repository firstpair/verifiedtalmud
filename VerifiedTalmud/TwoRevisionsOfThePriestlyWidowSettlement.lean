import VerifiedTalmud.Catalog
/-! 12b:1. Rav Ashi’s chronology begins on 12a at one hundred dinars. The court doubled the widow’s settlement in response to disrespect. The intervening amount equaled the two hundred dinars of the Israelite bride in the comparison. After prospective husbands withdrew, the earlier amount returned. -/
namespace Talmud.TwoRevisionsOfThePriestlyWidowSettlement
open Catalog

def words : List String := ["כיון", "דחזו", "דמזלזלי", "בהו", "תקינו", "להו", "מאתן", "כיון", "דחזו", "דקא", "פרשין", "מינייהו", "דאמרי", "עד", "דנסבינן", "אלמנת", "כהנים", "ניזיל", "ניסיב", "בתולה", "בת", "ישראל", "אהדרינהו", "למלתייהו:"]

abbrev settlement637 (raised restored : Bool) := if raised && !restored then 200 else 100

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["כיון", "דחזו", "דמזלזלי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["כיון", "דחזו", "דמזלזלי", "בהו", "תקינו", "להו", "מאתן"]) ∧
    (settlement637 true false = 2 * settlement637 false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["כיון", "דחזו", "דקא", "פרשין", "מינייהו"] ∧
     (words.drop 22).take 2 = ["אהדרינהו", "למלתייהו:"]) ∧
    (settlement637 true true = settlement637 false false ∧ settlement637 true true < 200) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRevisionsOfThePriestlyWidowSettlement
