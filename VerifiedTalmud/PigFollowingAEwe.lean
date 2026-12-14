import VerifiedTalmud.Catalog
/-! 24a:13–14. The flag marks a pig-like young seen following the ewe; the pair says whether the ewe is exempt from the firstborn and whether the young is forbidden to eat. Rabba bar bar Ḥana in Rabbi Yoḥanan’s name rules both: exempt, and forbidden until Elijah comes. The number names the authority: 1 Rabban Shimon ben Gamliel, 2 the Rabbis. The exemption follows Rabban Shimon ben Gamliel and the prohibition the Rabbis. He is taken as Rabban Shimon ben Gamliel II. -/
namespace Talmud.PigFollowingAEwe
open Catalog

def paragraph13 : List String := ["ארבב\"ח", "אר\"י", "ראה", "חזיר", "שכרוך", "אחר", "רחל", "פטורה", "מן", "הבכורה", "ואסור", "באכילה", "(הושע", "י,", "יב)", "עד", "יבא", "ויורה", "צדק", "לכם"]
def paragraph14 : List String := ["פטור", "מן", "הבכורה", "כמאן", "כרשב\"ג", "ואסור", "באכילה", "כרבנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev pigRuling (followsEwe : Bool) : Bool × Bool := (followsEwe, followsEwe)
abbrev clauseSource (exemptClause : Bool) : Nat := if exemptClause then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 1 = ["ארבב\"ח"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["אר\"י"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 5 = ["ראה", "חזיר", "שכרוך", "אחר", "רחל"]) ∧
    (pigRuling true = (true, true) ∧ pigRuling false = (false, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 5 = ["פטור", "מן", "הבכורה", "כמאן", "כרשב\"ג"]) ∧
    (clauseSource true = 1 ∧ clauseSource false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PigFollowingAEwe
