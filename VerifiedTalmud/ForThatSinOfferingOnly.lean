import VerifiedTalmud.Catalog
/-! 9b:20–22. The first flag marks slaughter for that very sin-offering and the second his version. The first flag marks a change of owner; the second that the other person owes an offering for a sin punishable by karet (blood, idolatry), unlike a nazirite or a leper. That reading of the distinction is the modeling assumption. -/
namespace Talmud.ForThatSinOfferingOnly
open Catalog

def paragraph20 : List String := ["רב", "אחא", "בריה", "דרבא", "מתני", "כולהו", "לפסולא", "מ\"ט", "(ויקרא", "ד,", "לג)", "ושחט", "אותה", "לחטאת", "לשם", "אותה", "חטאת"]
def paragraph21 : List String := ["א\"ל", "רב", "אשי", "לרב", "אחא", "בריה", "דרבא", "[בעיא", "דרבא]", "היכי", "מתניתו", "לה"]
def paragraph22 : List String := ["אמר", "ליה", "אנן", "בשינוי", "בעלים", "מתנינן", "לה", "[והכי", "מתנינן", "לה]", "אמר", "רבא", "חטאת", "חלב", "ששחטה", "על", "מי", "שמחוייב", "חטאת", "דם", "וחטאת", "עבודת", "כוכבים", "פסולה", "על", "מי", "שמחוייב", "חטאת", "נזיר", "וחטאת", "מצורע", "כשירה"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev validAha (forThatOffering ahaVersion : Bool) := forThatOffering || !ahaVersion
abbrev fitForOwner (changedOwner otherOwesKaretOffering : Bool) := !(changedOwner && otherOwesKaretOffering)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בריה", "דרבא", "מתני"]) else
  if p = «rav-ashi» then decide ((words.drop 17).take 3 = ["א\"ל", "רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 39).take 3 = ["אמר", "רבא", "חטאת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["לשם", "אותה", "חטאת"]) ∧
    (validAha f true = f ∧ validAha f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 53).take 8 = ["על", "מי", "שמחוייב", "חטאת", "נזיר", "וחטאת", "מצורע", "כשירה"]) ∧
    (fitForOwner true k = !k ∧ fitForOwner false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ForThatSinOfferingOnly
