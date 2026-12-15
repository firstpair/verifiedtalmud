import VerifiedTalmud.Catalog
/-! 5:8:5. Contracts that write “if he hates, if she hates”. Rebbi Yose (written יוסה with a full stop) is left unnamed. The first flag marks a monetary condition, the second that it is written. It is a monetary condition, and these conditions stand; a non-monetary one would not be validated this way. -/
namespace Talmud.IfHeHatesIfSheHates
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֶה.", "אִילֵּין", "דְּכָתְבִין.", "אִין", "שְׂנָא", "אִין", "שְׂנָאת.", "תְּנַיי", "מָמוֹן.", "וּתְנַיָין", "קַיָים."]

abbrev clauseValid (monetary written : Bool) : Bool := monetary && written

theorem textualCase (m : Bool) :
    ((words.drop 5).take 3 = ["אִין", "שְׂנָא", "אִין"]) ∧
    (clauseValid true true = true ∧ clauseValid m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    ((words.drop 11).take 1 = ["וּתְנַיָין"]) ∧
    (clauseValid false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IfHeHatesIfSheHates
