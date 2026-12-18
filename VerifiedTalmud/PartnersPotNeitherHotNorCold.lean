import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:25–26. The first flag says the structure belongs to one person, the second that its obligation is by Torah law; view 0 is Rava of Parzakya, view 1 Ravina. A sukka is an individual’s and he reminds himself; an alleyway belongs to many who rely on each other, as the partners’ pot is neither hot nor cold. For Ravina only whether the obligation is by Torah law matters: the sukka needs no reinforcement, the rabbinic alleyway does. -/
namespace Talmud.PartnersPotNeitherHotNorCold
open Catalog

def paragraph25 : List String := ["אמר", "רבא", "מפרזקיא", "סוכה", "דליחיד", "היא", "רמי", "אנפשיה", "ומדכר", "מבוי", "דלרבי'", "היא", "סמכי", "אהדדי", "ולא", "מדכרי", "דאמרי", "אינשי", "קדרא", "דבי", "שותפי", "לא", "חמימא", "ולא", "קרירא"]
def paragraph26 : List String := ["רבינא", "אמר", "סוכה", "דאורייתא", "לא", "בעי", "חיזוק", "מבוי", "דרבנן", "בעי", "חיזוק"]

def words : List String := paragraph25 ++ paragraph26
abbrev fitAboveTwenty (individual torahLaw : Bool) (view : Nat) : Bool := if view = 0 then individual else torahLaw

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzakya» then decide ((words.drop 1).take 2 = ["רבא", "מפרזקיא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((paragraph26.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rava-of-parzakya» = true ∧
     (words.drop 3).take 6 = ["סוכה", "דליחיד", "היא", "רמי", "אנפשיה", "ומדכר"]) ∧
    (fitAboveTwenty true true 0 = true ∧ fitAboveTwenty false false 0 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rava-of-parzakya» = true ∧
     (words.drop 27).take 5 = ["סוכה", "דאורייתא", "לא", "בעי", "חיזוק"]) ∧
    (fitAboveTwenty a b 1 = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PartnersPotNeitherHotNorCold
