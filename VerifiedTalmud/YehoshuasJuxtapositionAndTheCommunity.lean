import VerifiedTalmud.Catalog
/-! 9a:9–12. The flags indicate karet for deliberate violation and a sin offering for error. Track only this comparison. Code the comparison with the individual as one and the verbal analogy as two. Rabbi is the subject of the subsequent question. -/
namespace Talmud.YehoshuasJuxtapositionAndTheCommunity
open Catalog

def paragraph9 : List String := ["ורבנן", "האי", "סברא", "מנא", "להו", "נפקא", "להו", "מדמקרי", "ליה", "ר'", "יהושע", "לבריה", "(במדבר", "טו,", "כט)", "תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "(במדבר", "טו,", "ל)", "והנפש", "אשר", "תעשה", "ביד", "רמה"]
def paragraph10 : List String := ["הוקשה", "כל", "התורה", "כולה", "לעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "אף", "כל", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]
def paragraph11 : List String := ["אשכחן", "יחיד", "ונשיא", "ומשיח", "בין", "בעבודת", "כוכבים", "ובין", "בשאר", "מצות", "צבור", "בעבודת", "כוכבים", "מנין", "אמר", "קרא", "ואם", "נפש", "וילמד", "עליון", "מתחתון"]
def paragraph12 : List String := ["אלא", "צבור", "בשאר", "מצות", "מנלן", "יליף", "מעיני", "מעיני", "ורבי", "האי", "תורה", "אחת", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "לפי", "שמצינו", "שחלק", "הכתוב", "בין", "יחידים", "למרובים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev meets (deliberate inadvertent : Bool) := deliberate && inadvertent
abbrev readers := («rabbi-yehoshua-b-hananyah»,«rabi»)
abbrev communal (idolatry : Bool) := if idolatry then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 2 = ["ר'", "יהושע"]) else
  if p = «rabi» then decide ((words.drop 85).take 1 = ["ורבי"]) else
  false

theorem textualCase (d i : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["נפקא", "להו", "מדמקרי", "ליה", "ר'", "יהושע", "לבריה"] ∧
     (words.drop 35).take 11 = ["מה", "עבודת", "כוכבים", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]) ∧
    (readers.1 = «rabbi-yehoshua-b-hananyah» ∧ (meets d i = false ↔ d = false ∨ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 66).take 8 = ["צבור", "בעבודת", "כוכבים", "מנין", "אמר", "קרא", "ואם", "נפש"] ∧
     (words.drop 78).take 7 = ["צבור", "בשאר", "מצות", "מנלן", "יליף", "מעיני", "מעיני"] ∧
     (words.drop 85).take 7 = ["ורבי", "האי", "תורה", "אחת", "מאי", "עביד", "ליה"]) ∧
    (communal true = 1 ∧ communal false = 2 ∧ readers.2 = «rabi» ∧ «rabbi-yehoshua-b-hananyah» ≠ «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehoshuasJuxtapositionAndTheCommunity
