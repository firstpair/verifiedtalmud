import VerifiedTalmud.Catalog
/-! 9b:3–5. The first flag says the ladder is a dovecote ladder, the second that it is carried to a dovecote. An attic ladder is not included in the permission, so he told them to forbid it. “From dovecote to dovecote” speaks of a dovecote ladder: that one is carried, an attic ladder is not. Rabbi Yehuda’s remark only explains the first tanna. -/
namespace Talmud.LadderFromDovecoteToDovecote
open Catalog

def paragraph3 : List String := ["בני", "רבי", "חייא", "נפוק", "לקרייתא", "כי", "אתו", "אמר", "להו", "אבוהון", "כלום", "מעשה", "בא", "לידכם", "אמרו", "לו", "סולם", "בא", "לידינו", "והתרנוהו", "אמר", "להם", "צאו", "ואסרו", "מה", "שהתרתם"]
def paragraph4 : List String := ["אינהו", "סבור", "מדקא", "אמר", "רבי", "יהודה", "בסולם", "של", "עליה", "לא", "פליגי", "מכלל", "דתנא", "קמא", "סבר", "פליגי", "ולא", "היא", "רבי", "יהודה", "טעמיה", "דתנא", "קמא", "קא", "מפרש"]
def paragraph5 : List String := ["ממאי", "מדקתני", "מוליכין", "את", "הסולם", "משובך", "לשובך", "ואי", "סלקא", "דעתך", "בסולם", "של", "עליה", "פליגי", "האי", "מוליכין", "את", "הסולם", "משובך", "לשובך", "מוליכין", "את", "הסולם", "לשובך", "מבעי", "ליה", "אלא", "לאו", "הכי", "קאמר", "של", "שובך", "אין", "של", "עליה", "לא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayCarry (dovecoteLadder toDovecote : Bool) : Bool := dovecoteLadder && toDovecote

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["בני", "רבי", "חייא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 4 = ["מדקא", "אמר", "רבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 4 = ["צאו", "ואסרו", "מה", "שהתרתם"]) ∧
    (mayCarry false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 81).take 6 = ["של", "שובך", "אין", "של", "עליה", "לא"]) ∧
    (mayCarry true true = true ∧ mayCarry true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LadderFromDovecoteToDovecote
