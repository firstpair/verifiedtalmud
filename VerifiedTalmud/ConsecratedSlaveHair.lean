import VerifiedTalmud.Catalog
/-! 39a:4–5. The first flag marks his hair and the second Rabban Shimon ben Gamliel’s view. The tanna is taken as the second of that name. A dispute about sanctity should have been worded “sacred” and “not sacred,” not in terms of misuse. -/
namespace Talmud.ConsecratedSlaveHair
open Catalog

def paragraph4 : List String := ["לימא", "כתנאי", "המקדיש", "עבדו", "אין", "מועלין", "בו", "רבן", "שמעון", "בן", "גמליאל", "אומר", "מועלין", "בשערו", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "קדוש", "ומר", "סבר", "לא", "קדוש"]
def paragraph5 : List String := ["ותסברא", "האי", "מועלין", "בו", "ואין", "מועלין", "בו", "האי", "קדוש", "ואינו", "קדוש", "מיבעי", "ליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev misuse (hair gamlielView : Bool) := hair && gamlielView
abbrev wordingFits (aboutSanctity wordedAsMisuse : Bool) := !(aboutSanctity && wordedAsMisuse)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 7).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (h g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 10 = ["אין", "מועלין", "בו", "רבן", "שמעון", "בן", "גמליאל", "אומר", "מועלין", "בשערו"]) ∧
    (misuse h g = true ↔ h = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 6 = ["האי", "קדוש", "ואינו", "קדוש", "מיבעי", "ליה"]) ∧
    (wordingFits true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ConsecratedSlaveHair
