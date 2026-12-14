import VerifiedTalmud.Catalog
/-! 10:2:8. The first flag marks an oven in which forbidden meat was roasted (the topic of the preceding paragraphs), the second a firing with dry branches. The model assumes that firing with dry branches is what restores such an oven for use. Rav Ḥiyya bar Ashi transmits the ruling in the name of Rav; the function maps the reporter to the authority he cites and leaves anyone else unchanged. -/
namespace Talmud.OvenFiredWithDryBranches
open Catalog

def words : List String := ["הָדֵין", "טַוִויָּה", "רַב", "חִיָיה", "בַּר", "אַשִׁי", "בְשֵׁם", "רַב", "מַשְׁגֵּר", "לֵיהּ", "בְּחָרוּתָה."]

abbrev fitForUse (roastedForbidden firedWithBranches : Bool) : Bool := !roastedForbidden || firedWithBranches
abbrev authority (reporter : Person) : Person := if reporter = «rav-chiya-b-ashi» then «rav» else reporter

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 4 = ["רַב", "חִיָיה", "בַּר", "אַשִׁי"]) else
  if p = «rav» then decide ((words.drop 2).take 1 = ["רַב"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["מַשְׁגֵּר", "לֵיהּ", "בְּחָרוּתָה."]) ∧
    (fitForUse r f = false ↔ r = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["רַב", "חִיָיה", "בַּר", "אַשִׁי", "בְשֵׁם", "רַב"]) ∧
    (authority «rav-chiya-b-ashi» = «rav» ∧ authority «rav» = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OvenFiredWithDryBranches
