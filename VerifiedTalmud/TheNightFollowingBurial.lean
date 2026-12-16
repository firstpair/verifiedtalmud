import VerifiedTalmud.Catalog
/-! 101a:1. The reply continues the discussion of Rabbi Yehuda HaNasi on 100b. Model two possible grounds for an extension through the night. Reinforcement permits the extension even for a rabbinic day. Compare the day of death with a later burial day. Both following nights can be restricted by rabbinic law. The Boolean output records only that the restriction applies. -/
namespace Talmud.TheNightFollowingBurial
open Catalog

def words : List String := ["וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]

abbrev night984 (dayTorah reinforced : Bool) := dayTorah || reinforced

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["וחכמים", "עשו", "חיזוק"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]) ∧
    (night984 d r = true ∧ d = false ↔ d = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 6 = ["עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]) ∧
    (night984 true true = night984 false true ∧ night984 false true ≠ night984 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheNightFollowingBurial
