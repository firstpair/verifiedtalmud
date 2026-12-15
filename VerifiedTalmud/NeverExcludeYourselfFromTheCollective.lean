import VerifiedTalmud.Catalog
/-! 49b:16–17. The first flag says the leader says “Bless” rather than “Let us bless”, the second that he is counted among the group. One who says “Let us bless” never excludes himself. With three and himself the leader says “Bless”: if he is counted, he excludes himself, against Shmuel. -/
namespace Talmud.NeverExcludeYourselfFromTheCollective
open Catalog

def paragraph16 : List String := ["גמ׳", "אמר", "שמואל", "לעולם", "אל", "יוציא", "אדם", "את", "עצמו", "מן", "הכלל"]
def paragraph17 : List String := ["תנן", "בשלשה", "והוא", "אומר", "ברכו"]

def words : List String := paragraph16 ++ paragraph17
abbrev excludesSelf (saysBlessYe leaderCounted : Bool) : Bool := saysBlessYe && leaderCounted

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["לעולם", "אל", "יוציא", "אדם", "את", "עצמו", "מן", "הכלל"]) ∧
    (excludesSelf false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 5 = ["תנן", "בשלשה", "והוא", "אומר", "ברכו"]) ∧
    (excludesSelf true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NeverExcludeYourselfFromTheCollective
