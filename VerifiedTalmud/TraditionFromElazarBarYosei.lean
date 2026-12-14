import VerifiedTalmud.Catalog
/-! 17a:10–11. He asked Rabbi Shimon ben Yoḥai, who derived the impurity of their blood from “and this is the impure to you”. When his students praised Rabbi Shimon ben Yoḥai’s wisdom, Rabbi Matya ben Ḥarash said the derivation was a set tradition in the mouth of Rabbi Elazar bar Rabbi Yosei. -/
namespace Talmud.TraditionFromElazarBarYosei
open Catalog

def paragraph10 : List String := ["שאל", "רבי", "מתיא", "בן", "חרש", "את", "רבי", "שמעון", "בן", "יוחאי", "בעיר", "[רומי]", "מנין", "לדם", "שרצים", "שהוא", "טמא", "א\"ל", "דאמר", "קרא", "(ויקרא", "יא,", "כט)", "וזה", "לכם", "הטמא"]
def paragraph11 : List String := ["אמרו", "לו", "תלמידיו", "חכים", "ליה", "בן", "יוחאי", "אמר", "להם", "תלמוד", "ערוך", "בפיו", "של", "רבי", "אלעזר", "בר", "רבי", "יוסי", "שפעם", "אחת", "גזרה", "המלכות", "גזרה", "שלא", "ישמרו", "את", "השבת", "ושלא", "ימולו", "את", "בניהם", "ושיבעלו", "את", "נדות"]

def words : List String := paragraph10 ++ paragraph11
abbrev askedOf (p : Person) : Option Person := if p = «rabbi-mattia-b-heresh» then some «shimon-bar-yochai» else none
abbrev originOf (p : Person) : Person := if p = «shimon-bar-yochai» then «rabbi-elazar-b-yose» else p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mattia-b-heresh» then decide ((words.drop 1).take 4 = ["רבי", "מתיא", "בן", "חרש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 5 = ["את", "רבי", "שמעון", "בן", "יוחאי"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 39).take 5 = ["רבי", "אלעזר", "בר", "רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-mattia-b-heresh» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 12).take 5 = ["מנין", "לדם", "שרצים", "שהוא", "טמא"]) ∧
    (askedOf «rabbi-mattia-b-heresh» = some «shimon-bar-yochai» ∧ askedOf «shimon-bar-yochai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-mattia-b-heresh» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 35).take 9 = ["תלמוד", "ערוך", "בפיו", "של", "רבי", "אלעזר", "בר", "רבי", "יוסי"]) ∧
    (originOf «shimon-bar-yochai» = «rabbi-elazar-b-yose» ∧ originOf «rabbi-elazar-b-yose» = «rabbi-elazar-b-yose») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TraditionFromElazarBarYosei
