import VerifiedTalmud.Catalog
/-! 60a:16. Count the raped, the seduced, and the one whose hymen was torn by wood once each. The flags record a betrothal and a divorce from that betrothal. The betrothed is excluded; the one divorced from betrothal is included again. -/
namespace Talmud.SisterBetrothedAndDivorced
open Catalog

def words : List String := ["ורבי", "יוסי", "ורבי", "שמעון", "מאי", "טעמייהו", "דרשי", "הכי", "ולאחותו", "הבתולה", "פרט", "לאנוסה", "ומפותה", "ומוכת", "עץ", "אשר", "לא", "היתה", "פרט", "לארוסה", "הקרובה", "לרבות", "ארוסה", "שנתגרשה", "אליו", "לרבות", "את", "הבוגרת", "הקרובה", "לרבות", "ארוסה", "שנתגרשה"]

abbrev defilesFor (betrothed divorcedFromBetrothal : Bool) := !betrothed || divorcedFromBetrothal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ורבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (raped seduced torn : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 5 = ["פרט", "לאנוסה", "ומפותה", "ומוכת", "עץ"]) ∧
    (raped = 1 → seduced = 1 → torn = 1 → raped + seduced + torn = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 6 = ["פרט", "לארוסה", "הקרובה", "לרבות", "ארוסה", "שנתגרשה"]) ∧
    (defilesFor b d = false ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.SisterBetrothedAndDivorced
