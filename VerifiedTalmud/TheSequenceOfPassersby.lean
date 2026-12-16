import VerifiedTalmud.Catalog
/-! 7a:7. The seven episodes in paragraphs eight through fourteen begin with hearing an insult in silence, repeated theft, seven pits and singing after judgment. These labels describe the episodes rather than expanding each cue as a name. The remaining passersby speak of a lowered basket, betrayal by a trusted person and the change in a couple’s love. The next paragraph continues that last illustration. -/
namespace Talmud.TheSequenceOfPassersby
open Catalog

def words : List String := ["שמע\"י", "ושת\"י", "שב\"ע", "זמירו\"ת", "הו\"א", "סימן:"]

abbrev incidents805 := ["silence","theft","pits","judgment","basket","betrayal","love"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["שמע\"י", "ושת\"י", "שב\"ע", "זמירו\"ת", "הו\"א", "סימן:"]) ∧
    (incidents805.take 4 = ["silence","theft","pits","judgment"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 6 = ["שמע\"י", "ושת\"י", "שב\"ע", "זמירו\"ת", "הו\"א", "סימן:"]) ∧
    (incidents805.drop 4 = ["basket","betrayal","love"] ∧ incidents805.length = 7 ∧ incidents805.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSequenceOfPassersby
