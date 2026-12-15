import VerifiedTalmud.Catalog
/-! 49a:15. Marriage to a priest’s daughter precedes the illness in the account. The ordering makes no causal claim. Yehoshua is the speaker and Aaron the ancestor whose attitude he imagines. The remark is attributed to Yehoshua alone. -/
namespace Talmud.YehoshuasRemarkAboutAaron
open Catalog

def words : List String := ["ר'", "יהושע", "נסיב", "כהנתא", "חלש", "אמר", "לא", "ניחא", "ליה", "לאהרן", "דאדבק", "בזרעיה", "דהוי", "ליה", "חתנא", "כי", "אנא"]

inductive Event where | marriage | illness | remark deriving DecidableEq
abbrev narrative : List Event := [.marriage,.illness,.remark]
abbrev remark := («rabbi-yehoshua-b-hananyah»,«aaron»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["ר'", "יהושע"]) else
  if p = «aaron» then decide ((words.drop 9).take 1 = ["לאהרן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 5 = ["ר'", "יהושע", "נסיב", "כהנתא", "חלש"]) ∧
    (narrative.take 2 = [.marriage,.illness]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 6).take 6 = ["לא", "ניחא", "ליה", "לאהרן", "דאדבק", "בזרעיה"]) ∧
    (remark.1 = «rabbi-yehoshua-b-hananyah» ∧ remark.2 = «aaron» ∧ narrative.drop 2 = [.remark]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehoshuasRemarkAboutAaron
