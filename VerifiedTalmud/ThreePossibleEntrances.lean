import VerifiedTalmud.Catalog
/-! 19a:20. The three possibilities in Resh Lakish’s teaching name distinct entrances. Choosing one of these entrances determines the corresponding hypothesis. Within the three hypotheses, ruling out Beit She’an and Domaskenin leaves the Arabian case. The argument makes no assertion about which hypothesis holds. -/
namespace Talmud.ThreePossibleEntrances
open Catalog

def words : List String := ["גן", "עדן", "אמר", "ריש", "לקיש", "אם", "בארץ", "ישראל", "הוא", "בית", "שאן", "פתחו", "ואם", "בערביא", "בית", "גרם", "פתחו", "ואם", "בין", "הנהרות", "הוא", "דומסקנין", "פתחו", "בבבל", "אביי", "משתבח", "בפירי", "דמעבר", "ימינא", "רבא", "משתבח", "בפירי", "דהרפניא:"]

inductive Region where | land | arabia | rivers
def entrance : Region → String
  | .land => "בית שאן"
  | .arabia => "בית גרם"
  | .rivers => "דומסקנין"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (a b : Region) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 18 = ["אם", "בארץ", "ישראל", "הוא", "בית", "שאן", "פתחו", "ואם", "בערביא", "בית", "גרם", "פתחו", "ואם", "בין", "הנהרות", "הוא", "דומסקנין", "פתחו"]) ∧
    (entrance a = entrance b → a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [entrance]

theorem consequence (r : Region) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 7 = ["אם", "בארץ", "ישראל", "הוא", "בית", "שאן", "פתחו"] ∧
     (words.drop 17).take 6 = ["ואם", "בין", "הנהרות", "הוא", "דומסקנין", "פתחו"]) ∧
    (entrance r ≠ "בית שאן" → entrance r ≠ "דומסקנין" → r = .arabia) := by
  refine ⟨by decide, ?_⟩
  cases r <;> simp [entrance]

end Talmud.ThreePossibleEntrances
