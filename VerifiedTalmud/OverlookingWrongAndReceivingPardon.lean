import VerifiedTalmud.Catalog
/-! 28a:14. The saying promises removal of all offenses for one who forgoes exacting retribution. The count concerns this promise only. The one who overlooks others’ wrongs receives pardon. Under the promise no remainder survives, regardless of the initial count. -/
namespace Talmud.OverlookingWrongAndReceivingPardon
open Catalog

def words : List String := ["ולא", "עמדתי", "על", "מדותי", "דאמר", "רבא", "כל", "המעביר", "על", "מדותיו", "מעבירין", "ממנו", "כל", "פשעיו", "שנאמר", "(מיכה", "ז,", "יח)", "נושא", "עון", "ועובר", "על", "פשע", "למי", "נושא", "עון", "למי", "שעובר", "על", "פשע"]

abbrev removedByPromise (overlooks : Bool) (offenses : Nat) := if overlooks then offenses else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["כל", "המעביר", "על", "מדותיו", "מעבירין", "ממנו", "כל", "פשעיו"]) ∧
    (removedByPromise true n = n) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 7 = ["למי", "נושא", "עון", "למי", "שעובר", "על", "פשע"]) ∧
    (n - removedByPromise true n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [removedByPromise]

end Talmud.OverlookingWrongAndReceivingPardon
