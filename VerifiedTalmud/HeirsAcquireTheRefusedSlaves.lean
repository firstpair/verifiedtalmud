import VerifiedTalmud.Catalog
/-! 24b:4–5. The first flag selects Rabban Shimon ben Gamliel’s view, the second says the recipient said “I do not want them.” For him the heirs acquire them at once. He is taken to be Rabban Shimon ben Gamliel II, as in the baraitot of the Mishnaic generation. The first flag says the gift was accepted, the second that it was given on condition of acceptance. A gift given with the intention that it be accepted returns to its owner when refused. -/
namespace Talmud.HeirsAcquireTheRefusedSlaves
open Catalog

def paragraph4 : List String := ["מיתיבי", "הכותב", "נכסיו", "לאחרים", "והיו", "בהן", "עבדים", "ואמר", "הלה", "אי", "אפשי", "בהן", "אם", "היה", "רבו", "שני", "כהן", "אוכלין", "בתרומה", "רשב\"ג", "אומר", "כיון", "שאמר", "אי", "אפשי", "בהן", "כבר", "זכו", "בהן", "יורשין"]
def paragraph5 : List String := ["בשלמא", "לרשב\"ג", "קסבר", "כי", "יהיב", "איניש", "מתנה", "אדעתא", "דמקבלין", "לה", "מיניה", "כי", "לא", "מקבלין", "לה", "מיניה", "הדרא", "למרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev heirsAcquire (rsbgView refused : Bool) := rsbgView && refused
abbrev returnsToGiver (accepted giftForAcceptance : Bool) := !accepted && giftForAcceptance

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 4 = ["רשב\"ג", "אומר", "כיון", "שאמר"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 9 = ["כיון", "שאמר", "אי", "אפשי", "בהן", "כבר", "זכו", "בהן", "יורשין"]) ∧
    (heirsAcquire r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (a g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 41).take 7 = ["כי", "לא", "מקבלין", "לה", "מיניה", "הדרא", "למרה"]) ∧
    (returnsToGiver a g = true ↔ a = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

end Talmud.HeirsAcquireTheRefusedSlaves
