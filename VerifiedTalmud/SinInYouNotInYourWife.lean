import VerifiedTalmud.Catalog
/-! 29b:4–5. The sin of delay rests on the vower, not on the offering; the first flag marks the vower himself, the second the delay. Rabbi Elazar (some say Rabbi Yoḥanan; both read as the Amoraim) taught that a wife dies when creditors press a man who cannot pay; one might think the sin of a delayed vow also kills her, so ben Azzai reads “in you, not in your wife”. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. -/
namespace Talmud.SinInYouNotInYourWife
open Catalog

def paragraph4 : List String := ["ואכתי", "מהתם", "נפקא", "(דברים", "כג,", "כב)", "והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"]
def paragraph5 : List String := ["ובן", "עזאי", "ההוא", "מבעי", "ליה", "והיה", "בך", "חטא", "ולא", "באשתך", "חטא", "סלקא", "דעתך", "אמינא", "הואיל", "ואמר", "רבי", "אלעזר", "ואיתימא", "רבי", "יוחנן", "אין", "אשתו", "של", "אדם", "מתה", "אא\"כ", "מבקשין", "ממנו", "ממון", "ואין", "לו", "שנאמר", "(משלי", "כב,", "כז)", "אם", "אין", "לך", "לשלם", "למה", "יקח", "משכבך", "מתחתיך", "בהאי", "עון", "דבל", "תאחר", "נמי", "מתה", "קמ\"ל:"]

def words : List String := paragraph4 ++ paragraph5
abbrev bearsSin (isVower delayed : Bool) : Bool := isVower && delayed
abbrev wifeDies (pressed cannotPay : Bool) : Bool := pressed && cannotPay

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 12).take 2 = ["ובן", "עזאי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"]) ∧
    (bearsSin false d = false ∧ bearsSin true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c d : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 5 = ["מבקשין", "ממנו", "ממון", "ואין", "לו"]) ∧
    (wifeDies true c = c ∧ bearsSin false d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.SinInYouNotInYourWife
