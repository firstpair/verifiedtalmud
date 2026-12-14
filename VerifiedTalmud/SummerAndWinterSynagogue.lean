import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:8–9. The flag records that another synagogue is available. The concern for neglect remains, while the concern for a place to pray is met. They rebuilt the summer synagogue in winter and the winter one in summer, so the other was always in use. -/
namespace Talmud.SummerAndWinterSynagogue
open Catalog

def paragraph8 : List String := ["אמר", "רב", "חסדא", "לא", "ליסתור", "איניש", "בי", "כנישתא", "עד", "דבני", "בי", "כנישתא", "אחריתי", "איכא", "דאמרי", "משום", "פשיעותא", "ואיכא", "דאמרי", "משום", "צלויי"]
def paragraph9 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאיכא", "(בי", "כנישתא", "אחריתי)", "מרימר", "ומר", "זוטרא", "סתרי", "ובנו", "בי", "קייטא", "בסיתווא", "ובנו", "בי", "סיתווא", "בקייטא"]

def words : List String := paragraph8 ++ paragraph9
abbrev negligenceConcern (_hasOther : Bool) := true
abbrev prayerConcern (hasOther : Bool) := !hasOther

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «mareimar» then decide ((words.drop 29).take 1 = ["מרימר"]) else
  if p = «mar-zutra» then decide ((words.drop 30).take 2 = ["ומר", "זוטרא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 15).take 2 = ["משום", "פשיעותא"] ∧
     (words.drop 19).take 2 = ["משום", "צלויי"]) ∧
    (negligenceConcern o ≠ prayerConcern o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 32).take 9 = ["סתרי", "ובנו", "בי", "קייטא", "בסיתווא", "ובנו", "בי", "סיתווא", "בקייטא"]) ∧
    (prayerConcern o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SummerAndWinterSynagogue
