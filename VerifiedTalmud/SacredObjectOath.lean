import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SacredObjectOath
open Catalog

/- SOURCE: Shevuot 38b:20–22.
MODELING: NameOnly denotes the special Name. Compare the stricter name test with Ashi’s answer retaining the object requirement while accepting appellations. -/

def strictCase (nameOnly : Prop) (holding : Prop) := nameOnly ∧ holding

def broad (p : Person) (nameOnly : Prop) (substitute : Prop) (holding : Prop) := p=«rav-ashi» ∧ (nameOnly ∨ substitute) ∧ holding

def attribution20 : List String := ["גמ׳", "היכי", "משבעינן", "ליה", "אמר", "רב", "יהודה", "אמר", "רב", "משביעין", "אותו", "בשבועה", "האמורה", "בתורה", "דכתיב", "(בראשית", "כד,", "ג)", "ואשביעך", "בה'", "אלהי", "השמים"]
def attribution21 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "כמאן", "כרבי", "חנינא", "בר", "אידי", "דאמר", "בעינן", "שם", "המיוחד"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution20.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution20.drop 8).take 2 = ["רב", "משביעין"]) else
  if p = «ravina-(i)» then decide ((attribution21.drop 2).take 1 = ["רבינא"]) else
  if p = «rabbi-hanina-bar-idi» then decide ((attribution21.drop 6).take 4 = ["כרבי", "חנינא", "בר", "אידי"]) else
  false

theorem newlyAdmitted (nameOnly : Prop) (substitute : Prop) (holding : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ravina-(i)» = true ∧
     participant «rabbi-hanina-bar-idi» = true) ∧
    (broad «rav-ashi» nameOnly substitute holding ∧ ¬strictCase nameOnly holding ↔ substitute ∧ ¬nameOnly ∧ holding) := by
  refine ⟨by decide, ?_⟩
  unfold strictCase broad at *
  grind

theorem independentCondition (nameOnly : Prop) (substitute : Prop) (holding : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ravina-(i)» = true ∧
     participant «rabbi-hanina-bar-idi» = true) ∧
    (nameOnly ∨ substitute → (broad «rav-ashi» nameOnly substitute holding ↔ holding)) := by
  refine ⟨by decide, ?_⟩
  unfold broad at *
  grind

end Talmud.SacredObjectOath
