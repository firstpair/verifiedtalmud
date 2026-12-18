import VerifiedTalmud.Catalog
/-! 55a:1–2. Three topics. One who writes all to his sons. -/
namespace Talmud.EnhancementOathSabbatical
open Catalog

def paragraph1 : List String := ["לשבח", "לשבועה", "ולשביעית"]
def paragraph2 : List String := ["ולכותב", "כל", "נכסיו", "לבניו", "לגבות", "מן", "הקרקע", "ומן", "הזיבורית", "וכל", "זמן", "שהיא", "בבית", "אביה", "ולכתובת", "בנין", "דכרין"]

def words : List String := paragraph1 ++ paragraph2
abbrev topics3178 : List String := ["enhancement","oath","sabbatical"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["לשבח", "לשבועה", "ולשביעית"]) ∧
    (topics3178.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["ולכותב", "כל", "נכסיו", "לבניו"]) ∧
    (topics3178.head? = some "enhancement") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnhancementOathSabbatical
