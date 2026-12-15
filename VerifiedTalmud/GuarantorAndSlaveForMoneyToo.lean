import VerifiedTalmud.Catalog
/-! 7a:8–10. The flags say whether the rule was taught for betrothal, for money, and whether the case is monetary. In Rava’s name the guarantor and slave modes are extended to money; the reasoning that follows shows that neither case could be inferred from the other. A woman is content with any benefit, as Reish Lakish’s saying has it, so betrothal alone says nothing about money. The function gives the source cited for the betrothal side; the monetary side’s reason (a claim can be waived) cites no one. -/
namespace Talmud.GuarantorAndSlaveForMoneyToo
open Catalog

def paragraph8 : List String := ["איתמר", "נמי", "משמיה", "דרבא", "וכן", "לענין", "ממונא", "וצריכא"]
def paragraph9 : List String := ["דאי", "אשמועינן", "קידושין", "משום", "דהא", "איתתא", "ניחא", "לה", "בכל", "דהו", "כדריש", "לקיש", "דאמר", "ר\"ל", "טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו", "אבל", "ממונא", "אימא", "לא"]
def paragraph10 : List String := ["ואי", "אשמועינן", "ממונא", "משום", "דאיתיהיב", "למחילה", "אבל", "קידושין", "אימא", "לא", "צריכא:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev covered (taughtBetrothal taughtMoney isMoney : Bool) : Bool := if isMoney then taughtMoney else taughtBetrothal
abbrev reasonFor (isBetrothal : Bool) : Option Person := if isBetrothal then some «rabbi-shimon-b-lakish» else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 2 = ["כדריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["משמיה", "דרבא", "וכן", "לענין", "ממונא"]) ∧
    (covered false true true = true ∧ covered true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 6 = ["טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו"]) ∧
    (reasonFor true = some «rabbi-shimon-b-lakish» ∧ reasonFor false = none ∧ covered true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuarantorAndSlaveForMoneyToo
