import VerifiedTalmud.Catalog
/-! 33b:5–7. Three sets of tekia, terua, tekia: nine blasts. The first tanna: each individual is obligated like the prayer leader. Rabban Gamliel: the prayer leader fulfills the obligation of the many. The flags mark one’s own prayer, the leader’s prayer, and Rabban Gamliel’s view. -/
namespace Talmud.NineBlastsAndThePrayerLeader
open Catalog

def paragraph5 : List String := ["מתני׳", "סדר", "תקיעות", "שלש", "של", "שלש", "שלש", "שיעור", "תקיעה", "כשלש", "תרועות", "שיעור", "תרועה", "כשלש", "יבבות", "תקע", "בראשונה", "ומשך", "בשניה", "כשתים", "אין", "בידו", "אלא", "אחת"]
def paragraph6 : List String := ["מי", "שבירך", "ואחר", "כך", "נתמנה", "לו", "שופר", "תוקע", "ומריע", "ותוקע", "שלש", "פעמים"]
def paragraph7 : List String := ["כשם", "ששליח", "צבור", "חייב", "כך", "כל", "יחיד", "ויחיד", "חייב", "רבן", "גמליאל", "אומר", "שליח", "צבור", "מוציא", "את", "הרבים", "ידי", "חובתן:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev blasts : Nat := 3 * 3
abbrev fulfilled (self leader gamliel : Bool) := self || (leader && gamliel)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 45).take 3 = ["רבן", "גמליאל", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 6 = ["סדר", "תקיעות", "שלש", "של", "שלש", "שלש"]) ∧
    (blasts = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g l : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 48).take 6 = ["שליח", "צבור", "מוציא", "את", "הרבים", "ידי"]) ∧
    (fulfilled false true g = g ∧ fulfilled true l g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

end Talmud.NineBlastsAndThePrayerLeader
