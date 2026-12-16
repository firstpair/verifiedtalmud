import VerifiedTalmud.Catalog
/-! 32a:10. The three terms denote consecrated property, priestly portions and tithes. The doubled pronoun refers back to all three subjects before the characterization as essentials of Torah. -/
namespace Talmud.ThreeBodiesOfTorahInShabbat
open Catalog

def words : List String := ["תניא", "רשב\"ג", "אומר", "הלכות", "הקדש", "תרומות", "ומעשרות", "הן", "הן", "גופי", "תורה"]

abbrev subjects239 := (words.drop 4).take 3
abbrev predicate239 := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 4 = ["הלכות", "הקדש", "תרומות", "ומעשרות"]) ∧
    (subjects239 = ["הקדש","תרומות","ומעשרות"] ∧ subjects239.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 4 = ["הן", "הן", "גופי", "תורה"]) ∧
    (predicate239 = ["הן","הן","גופי","תורה"] ∧ subjects239.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeBodiesOfTorahInShabbat
