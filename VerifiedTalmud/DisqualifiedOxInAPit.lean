import VerifiedTalmud.Catalog
/-! 51a:28. The first flag marks an ox whose carcass belongs to its owner, the second that it fell. A disqualified consecrated ox belongs fully to no one, so the pit’s owner is exempt. “And the carcass shall be his” applies where the carcass belongs to the owner of the animal. -/
namespace Talmud.DisqualifiedOxInAPit
open Catalog

def words : List String := ["והאי", "והמת", "יהיה", "לו", "מבעי", "ליה", "לכדרבא", "דאמר", "רבא", "שור", "פסולי", "המוקדשין", "שנפל", "לבור", "פטור", "שנאמר", "והמת", "יהיה", "לו", "במי", "שהמת", "שלו"]

abbrev liableForPit (ownsCarcass fell : Bool) : Bool := fell && ownsCarcass

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["שור", "פסולי", "המוקדשין", "שנפל", "לבור", "פטור"]) ∧
    (liableForPit false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 19).take 3 = ["במי", "שהמת", "שלו"]) ∧
    (liableForPit true true = true ∧ liableForPit true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisqualifiedOxInAPit
