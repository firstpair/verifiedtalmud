import VerifiedTalmud.Catalog
/-! 15a:6–7. The flags mark that ואשאנה is read as ואשיאנה (“marry her off”) and that Rabbi Tarfon follows Beit Shammai. He would wed her himself only on the literal reading and only following Beit Shammai; the Gemara reads “marry her off”. The flags mark that Rabbi Tarfon expresses yearning and that another Sage, Rabbi Yoḥanan ben Nuri, would have changed the practice. His yearning is a novelty only as a rejection of Rabbi Yoḥanan ben Nuri’s view. -/
namespace Talmud.TarfonYearnsForTheRivalWife
open Catalog

def paragraph6 : List String := ["ת\"ש", "דא\"ר", "טרפון", "תאבני", "מתי", "תבא", "צרת", "הבת", "לידי", "ואשאנה", "אימא", "ואשיאנה"]
def paragraph7 : List String := ["והא", "תאבני", "קאמר", "לאפוקי", "מדרבי", "יוחנן", "בן", "נורי"]

def words : List String := paragraph6 ++ paragraph7
abbrev tarfonWouldWed (readMarryOff followsShammai : Bool) : Bool := !readMarryOff && followsShammai
abbrev yearningIsNovel (yearns otherSageWouldAbolish : Bool) : Bool := yearns && otherSageWouldAbolish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 2).take 1 = ["טרפון"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 17).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 10).take 2 = ["אימא", "ואשיאנה"]) ∧
    (tarfonWouldWed r s = true ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (y o : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 15).take 5 = ["לאפוקי", "מדרבי", "יוחנן", "בן", "נורי"]) ∧
    (yearningIsNovel y o = true ↔ y = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases o <;> decide

end Talmud.TarfonYearnsForTheRivalWife
