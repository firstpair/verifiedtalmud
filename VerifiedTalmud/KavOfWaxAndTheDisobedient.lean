import VerifiedTalmud.Catalog
/-! 29a:2–3. The flags mark Rabbi Yehuda’s view, a former relationship and a present one. Only on Rabbi Yehuda’s view does a relationship that ended still disqualify, and the letter from the West rules against him. The flags mark kinship and the litigants’ refusal to obey a ruling. Mar Ukva concedes they are not relatives and declines because they would not obey. He is not named in the Hebrew of these two paragraphs. -/
namespace Talmud.KavOfWaxAndTheDisobedient
open Catalog

def paragraph2 : List String := ["אמרו", "ליה", "מאי", "דעתיך", "כר'", "יהודה", "אנן", "מייתינן", "איגרתא", "ממערבא", "דאין", "הלכה", "כרבי", "יהודה"]
def paragraph3 : List String := ["אמר", "להו", "אטו", "בקבא", "דקירא", "אידבקנא", "בכו", "דלא", "קאמינא", "פסילנא", "לכו", "לדינא", "אלא", "משום", "דלא", "צייתיתו", "דינא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev disqualified (yehudaView wasRelative stillRelative : Bool) := stillRelative || (yehudaView && wasRelative)
abbrev recuses (related disobedient : Bool) := related || disobedient

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["דאין", "הלכה", "כרבי", "יהודה"]) ∧
    (disqualified false true false = false ∧ disqualified true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 3 = ["משום", "דלא", "צייתיתו"]) ∧
    (recuses false true = true ∧ recuses false false = false ∧ recuses true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.KavOfWaxAndTheDisobedient
