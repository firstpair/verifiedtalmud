import VerifiedTalmud.Catalog
/-! 100b:6. Use boat to boat for distinct vessels. The five listed routes are closed under reversal. Unlisted routes receive no classification here. Even adjacent boats need a tie under the stated rule. The same throwing exemption therefore coexists with different carrying permissions. -/
namespace Talmud.AdjacentBoatsAndTiedBoats
open Catalog

def words : List String := ["מתני׳", "הזורק", "מן", "הים", "ליבשה", "ומן", "היבשה", "לים", "ומן", "הים", "לספינה", "ומן", "הספינה", "לים", "ומן", "הספינה", "לחבירתה", "פטור", "ספינות", "קשורות", "זו", "בזו", "מטלטלין", "מזו", "לזו", "אם", "אינן", "קשורות", "אע\"פ", "שמוקפות", "אין", "מטלטלין", "מזו", "לזו:"]

inductive Shore866 where | sea | land | boat deriving DecidableEq
open Shore866
abbrev listed866 (src dst : Shore866) := (src,dst) ∈ [(sea,land),(land,sea),(sea,boat),(boat,sea),(boat,boat)]
abbrev carry866 (tied _adjacent : Bool) := tied

theorem textualCase (a b : Shore866) :
    ((words.drop 1).take 17 = ["הזורק", "מן", "הים", "ליבשה", "ומן", "היבשה", "לים", "ומן", "הים", "לספינה", "ומן", "הספינה", "לים", "ומן", "הספינה", "לחבירתה", "פטור"]) ∧
    (listed866 a b ↔ listed866 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (tied : Bool) :
    ((words.drop 18).take 7 = ["ספינות", "קשורות", "זו", "בזו", "מטלטלין", "מזו", "לזו"] ∧
     (words.drop 30).take 4 = ["אין", "מטלטלין", "מזו", "לזו:"]) ∧
    (listed866 boat boat ∧ (carry866 tied true = true ↔ tied = true)) := by
  refine ⟨by decide, ?_⟩
  cases tied <;> decide

end Talmud.AdjacentBoatsAndTiedBoats
