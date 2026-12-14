import VerifiedTalmud.Catalog
/-! 59b:11–12. The first flag marks that speech annuls the agency and the second that it annuls the bill of divorce itself. Both rulings stand when only the agency is annulled. The first flag marks Rav Naḥman’s ruling against Rav Sheshet’s; the second that the agency was annulled. -/
namespace Talmud.AnnullingTheAgentNotTheBill
open Catalog

def paragraph11 : List String := ["קשיא", "הילכתא", "אהילכתא", "אמרת", "הילכתא", "כרבי", "יוחנן", "וקיימא", "לן", "הילכתא", "כרב", "נחמן", "דאיבעיא", "להו", "מהו", "שיחזור", "ויגרש", "בו"]
def paragraph12 : List String := ["רב", "נחמן", "אמר", "חוזר", "ומגרש", "בו", "רב", "ששת", "אמר", "אינו", "חוזר", "ומגרש", "בו", "וקיימא", "לן", "הילכתא", "כותיה", "דרב", "נחמן", "נהי", "דבטליה", "מתורת", "שליח", "מתורת", "גט", "לא", "בטליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev consistent (annulsAgency annulsBill : Bool) := annulsAgency && !annulsBill
abbrev mayDivorceWith (nahmanRule annulledAgency : Bool) := nahmanRule || !annulledAgency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["כרבי", "יוחנן", "וקיימא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 4 = ["רב", "נחמן", "אמר", "חוזר"]) else
  if p = «rav-sheshet» then decide ((words.drop 24).take 3 = ["רב", "ששת", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 3 = ["קשיא", "הילכתא", "אהילכתא"]) ∧
    (consistent true b = !b ∧ consistent false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 37).take 8 = ["נהי", "דבטליה", "מתורת", "שליח", "מתורת", "גט", "לא", "בטליה"]) ∧
    (mayDivorceWith true a = true ∧ mayDivorceWith false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AnnullingTheAgentNotTheBill
