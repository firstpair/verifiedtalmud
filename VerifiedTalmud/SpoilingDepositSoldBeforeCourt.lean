import VerifiedTalmud.Catalog
/-! 38a:2. The first flag marks Rabban Shimon ben Gamliel’s view, the second spoiling produce; the first tanna, the first flag false, forbids touching it even when it spoils. The abbreviation רשב"ג in the Mishnah is taken as Rabban Shimon ben Gamliel, father of Rabbi. The flags mark a sale before a court and a sale on the owner’s behalf; such a sale is like returning a lost item to its owner. -/
namespace Talmud.SpoilingDepositSoldBeforeCourt
open Catalog

def words : List String := ["מתני׳", "המפקיד", "פירות", "אצל", "חבירו", "אפילו", "הן", "אבודין", "לא", "יגע", "בהן", "רשב\"ג", "אומר", "מוכרן", "בפני", "ב\"ד", "מפני", "שהוא", "כמשיב", "אבידה", "לבעלים:"]

abbrev maySell (rsbgView spoiling : Bool) := rsbgView && spoiling
abbrev returnsLostItem (soldBeforeCourt forOwner : Bool) := soldBeforeCourt && forOwner

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 6 = ["אפילו", "הן", "אבודין", "לא", "יגע", "בהן"]) ∧
    (maySell false s = false ∧ maySell true true = true ∧ maySell r false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 3 = ["מוכרן", "בפני", "ב\"ד"]) ∧
    (returnsLostItem true true = true ∧ returnsLostItem false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SpoilingDepositSoldBeforeCourt
