import VerifiedTalmud.Catalog
/-! 5b:14. Judgment needs three and compromise two: the difference is one. The flags mark that two judges adjudicated and that the process was a compromise. Litigants may retract from a judgment by two but not from a compromise by two. Rabban Shimon ben Gamliel in this baraita is taken to be Rabban Shimon ben Gamliel II. -/
namespace Talmud.CompromiseStrongerThanJudgment
open Catalog

def words : List String := ["איתיביה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "הדין", "בשלשה", "ופשרה", "בשנים", "ויפה", "כח", "פשרה", "מכח", "הדין", "ששנים", "שדנו", "בעלי", "דינין", "יכולין", "לחזור", "בהן", "ושנים", "שעשו", "פשרה", "אין", "בעלי", "דינין", "יכולין", "לחזור", "בהן"]

abbrev benchSize (judgment compromise : Nat) : Nat := judgment - compromise
abbrev mayRetract (adjudicatedByTwo compromise : Bool) : Bool := adjudicatedByTwo && !compromise

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (j c : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 4 = ["הדין", "בשלשה", "ופשרה", "בשנים"]) ∧
    (j = 3 → c = 2 → benchSize j c = 1) := by
  refine ⟨by decide, ?_⟩
  unfold benchSize
  omega

theorem consequence (t c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 7 = ["ששנים", "שדנו", "בעלי", "דינין", "יכולין", "לחזור", "בהן"]) ∧
    (mayRetract t c = true ↔ t = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.CompromiseStrongerThanJudgment
