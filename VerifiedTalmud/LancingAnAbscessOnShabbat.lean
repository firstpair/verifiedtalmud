import VerifiedTalmud.Catalog
/-! 6b:13. Rabbi Ami cites the teaching as an objection. The paragraph breaks off before the ruling; the teaching continues that he is exempt. -/
namespace Talmud.LancingAnAbscessOnShabbat
open Catalog

def words : List String := ["מתיב", "רבי", "אמי", "המפיס", "מורסא", "בשבת", "אם", "לעשות", "לה", "פה", "חייב", "ואם", "להוציא", "ממנה", "ליחה"]

abbrev liable (lances intendsOpening : Bool) := lances && intendsOpening

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["מתיב", "רבי", "אמי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 8 = ["המפיס", "מורסא", "בשבת", "אם", "לעשות", "לה", "פה", "חייב"]) ∧
    (liable true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 11).take 4 = ["ואם", "להוציא", "ממנה", "ליחה"]) ∧
    (liable m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LancingAnAbscessOnShabbat
