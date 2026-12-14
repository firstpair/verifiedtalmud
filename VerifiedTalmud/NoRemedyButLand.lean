import VerifiedTalmud.Catalog
/-! 26b:9–11. He did not trust that the agent would not seize and consume them. The flags are: the recipient is present, the giver trusts an agent, the transfer goes with land. With none of them he has no remedy; land always suffices. Rabban Gamliel, on a ship with the Elders, gave away a tithe he had yet to measure, attaching it to land. A transfer with land leaves no gap. -/
namespace Talmud.NoRemedyButLand
open Catalog

def paragraph9 : List String := ["וניזכינהו", "ניהליה", "אגב", "אחר", "לא", "סמכה", "דעתיה", "סבר", "שמיט", "ואכיל", "להו"]
def paragraph10 : List String := ["ואלא", "מאי", "אין", "לו", "תקנה", "ה\"ק", "למאי", "דלא", "סמכה", "דעתיה", "אין", "לו", "תקנה", "עד", "שיקנם", "על", "גבי", "קרקע"]
def paragraph11 : List String := ["תא", "שמע", "מעשה", "ברבן", "גמליאל", "וזקנים", "שהיו", "באים", "בספינה", "אמר", "להם", "רבן", "גמליאל", "לזקנים", "עישור", "שאני", "עתיד", "למוד"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev noRemedy (recipientPresent trustsAgent viaLand : Bool) : Bool := !recipientPresent && !trustsAgent && !viaLand

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 31).take 3 = ["מעשה", "ברבן", "גמליאל"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 7 = ["וניזכינהו", "ניהליה", "אגב", "אחר", "לא", "סמכה", "דעתיה"]) ∧
    (noRemedy false false false = true ∧ noRemedy p t true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 38).take 9 = ["אמר", "להם", "רבן", "גמליאל", "לזקנים", "עישור", "שאני", "עתיד", "למוד"]) ∧
    (noRemedy false t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoRemedyButLand
