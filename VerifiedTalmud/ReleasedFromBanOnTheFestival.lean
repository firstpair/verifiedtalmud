import VerifiedTalmud.Catalog
/-! 14b:16–17. The first flag marks a man whom the Sages released from a ban, the second the festival period. The baraita lists him among those who may shave during the festival. The first flag marks that the banned man appeased his opponent, the second that he came before the Rabbis. Rava reads “the Sages released him” as a release after he appeased his opponent and came before the Rabbis, not a release granted on the festival. -/
namespace Talmud.ReleasedFromBanOnTheFestival
open Catalog

def paragraph16 : List String := ["אמר", "אביי", "ת\"ש", "ומנודה", "שהתירו", "לו", "חכמים"]
def paragraph17 : List String := ["אמר", "רבא", "מי", "קתני", "שהתירוהו", "חכמים", "שהתירו", "לו", "חכמים", "קתני", "דאזל", "ופייסיה", "לבעל", "דיניה", "ואתי", "קמי", "דרבנן", "ושרו", "ליה"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayShave (releasedFromBan festival : Bool) := releasedFromBan || !festival
abbrev releaseShown (appeased cameBeforeRabbis : Bool) := appeased && cameBeforeRabbis

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 7).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["ומנודה", "שהתירו", "לו", "חכמים"]) ∧
    (mayShave true f = true ∧ mayShave false true = false ∧ mayShave false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["שהתירו", "לו", "חכמים", "קתני"]) ∧
    (releaseShown true true = true ∧ releaseShown false c = false ∧ releaseShown a false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.ReleasedFromBanOnTheFestival
