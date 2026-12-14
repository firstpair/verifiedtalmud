import VerifiedTalmud.Catalog
/-! 16a:10–11. The flag marks the Land of Israel proper, where no tithe is separated in the seventh year; Ammon and Moab lie outside it. They entered by one entrance and left by three. -/
namespace Talmud.OneEntranceAndThreeEntrances
open Catalog

def paragraph10 : List String := ["עמון", "ומואב", "מעשרין", "מעשר", "עני", "בשביעית", "ומקבלים", "גרים", "מן", "הקרדויין", "ומן", "התרמודים"]
def paragraph11 : List String := ["תנא", "כשנכנסו", "נכנסו", "בפתח", "אחד", "כשיצאו", "יצאו", "בשלשה", "פתחים", "פגע", "בו", "בר\"ע", "אקשי", "ליה", "ואוקמיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev poorTitheInSeventh (inTheLand : Bool) := !inTheLand

theorem textualCase  :
    ((words.drop 0).take 6 = ["עמון", "ומואב", "מעשרין", "מעשר", "עני", "בשביעית"]) ∧
    (poorTitheInSeventh false = true ∧ poorTitheInSeventh true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (entered left : Nat) :
    ((words.drop 13).take 8 = ["כשנכנסו", "נכנסו", "בפתח", "אחד", "כשיצאו", "יצאו", "בשלשה", "פתחים"]) ∧
    (entered = 1 → left = 3 → left - entered = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneEntranceAndThreeEntrances
