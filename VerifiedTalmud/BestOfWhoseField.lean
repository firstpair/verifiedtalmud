import VerifiedTalmud.Catalog
/-! 6b:12–13. The flags mark that we follow Rabbi Yishmael and that the payment is measured by the best field. For him it is the best field of the injured party. The flags mark that we follow Rabbi Akiva and that the claim is for damages. Then the injured party collects from the payer’s best land. -/
namespace Talmud.BestOfWhoseField
open Catalog

def paragraph12 : List String := ["לשלם", "תשלומי", "נזק", "ת\"ר", "(שמות", "כב,", "ד)", "מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "מיטב", "שדהו", "של", "ניזק", "ומיטב", "כרמו", "של", "ניזק", "דברי", "רבי", "ישמעאל"]
def paragraph13 : List String := ["ר'", "עקיבא", "אומר", "לא", "בא", "הכתוב", "אלא", "לגבות", "לנזקין", "מן", "העידית", "וק\"ו", "להקדש"]

def words : List String := paragraph12 ++ paragraph13
abbrev assessByVictim (ishmaelView bestField : Bool) : Bool := ishmaelView && bestField
abbrev collectFromBest (akivaView damages : Bool) : Bool := akivaView && damages

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 3 = ["דברי", "רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 24).take 2 = ["עקיבא", "אומר"]) else
  false

theorem textualCase (y b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 4 = ["מיטב", "שדהו", "של", "ניזק"]) ∧
    (assessByVictim y b = true ↔ y = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

theorem consequence (a d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 4 = ["לגבות", "לנזקין", "מן", "העידית"]) ∧
    (collectFromBest a d = true ↔ a = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.BestOfWhoseField
