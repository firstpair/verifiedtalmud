import VerifiedTalmud.Catalog
/-! 2a:16–17. The flags mark an unwitting sin and that the sinner would turn back once he knew. Only then is an offering brought. Rabbi Shimon ben Yosei transmits it; ר"ש here is taken as Rabbi Shimon bar Yoḥai, and the transmitter is left unnamed. The flags mark that he acted on the court’s ruling and that he would turn back on learning the truth. One who relies on the court would not turn back, so on this rule he would bring no offering at all. -/
namespace Talmud.RepentingFromKnowledgeAndTheCourt
open Catalog

def paragraph16 : List String := ["רבי", "שמעון", "בן", "יוסי", "אומר", "משום", "ר\"ש", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "ד,", "כב)", "אשר", "לא", "תעשינה", "בשגגה", "ואשם", "או", "הודע", "השב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו", "לא", "שב", "מידיעתו", "אינו", "מביא", "קרבן", "על", "שגגתו"]
def paragraph17 : List String := ["ואם", "איתא", "הא", "לא", "שב", "מידיעתו", "הוא"]

def words : List String := paragraph16 ++ paragraph17
abbrev bringsOffering (unwitting wouldRepent : Bool) : Bool := unwitting && wouldRepent
abbrev reliesOnCourt (followedRuling wouldRepent : Bool) : Bool := followedRuling && !wouldRepent

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["ר\"ש", "אינו", "צריך"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 6 = ["השב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו"]) ∧
    (bringsOffering u r = true ↔ u = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence (f r u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 6 = ["ואם", "איתא", "הא", "לא", "שב", "מידיעתו"]) ∧
    (reliesOnCourt f r = true → bringsOffering u r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> cases u <;> decide

end Talmud.RepentingFromKnowledgeAndTheCourt
