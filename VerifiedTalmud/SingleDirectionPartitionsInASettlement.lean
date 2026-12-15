import VerifiedTalmud.Catalog
/-! 17a:13–14. Assume the dimensions are otherwise valid. The two directions may be present together or separately. Compare initial permission in the stated cases, fixing a vertical-only partition. -/
namespace Talmud.SingleDirectionPartitionsInASettlement
open Catalog

def paragraph13 : List String := ["וחכמים", "אומרים", "אחד", "משני", "דברים:", "היינו", "ת\"ק"]
def paragraph14 : List String := ["איכא", "בינייהו", "יחיד", "ביישוב:"]

def words : List String := paragraph13 ++ paragraph14
abbrev sufficient (later lone settled vertical horizontal : Bool) := (vertical && horizontal) || ((vertical || horizontal) && (later || !(lone && settled)))

theorem textualCase (l s v h : Bool) :
    ((words.drop 0).take 7 = ["וחכמים", "אומרים", "אחד", "משני", "דברים:", "היינו", "ת\"ק"]) ∧
    (sufficient true l s v h = (v || h)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> cases v <;> cases h <;> decide

theorem consequence (l s : Bool) :
    ((words.drop 7).take 4 = ["איכא", "בינייהו", "יחיד", "ביישוב:"]) ∧
    (sufficient false l s true false ≠ sufficient true l s true false ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.SingleDirectionPartitionsInASettlement
