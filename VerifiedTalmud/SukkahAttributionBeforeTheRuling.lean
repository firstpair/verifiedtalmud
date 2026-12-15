import VerifiedTalmud.Catalog
/-! 22a:10. Separate the speaker’s title and personal name from his patronymic. Limit the attribution to the local Hebrew unit. The numerical rule is outside it. -/
namespace Talmud.SukkahAttributionBeforeTheRuling
open Catalog

def words : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר"]

abbrev patronymic := (words.drop 2).take 2
abbrev utterance := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) ∧
    (words.take 2 = ["רבן", "שמעון"] ∧ patronymic = ["בן", "גמליאל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 2 = ["גמליאל", "אומר"]) ∧
    (words[4]? = some "אומר" ∧ utterance = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkahAttributionBeforeTheRuling
