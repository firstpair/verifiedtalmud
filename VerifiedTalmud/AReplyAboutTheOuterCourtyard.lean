import VerifiedTalmud.Catalog
/-! 65b:12–14. In the dilemma addressed to Rav at 65b:11 an excuse might answer a later inquiry. An unexpected witness is a separate concern. The aligned explanation identifies the speaker of the proverb as Rav and reads his reply stringently. Leave the identity of his questioner Rabbi Eliezer unresolved. Assume the Jewish residents have joined and all other requirements hold. -/
namespace Talmud.AReplyAboutTheOuterCourtyard
open Catalog

def paragraph12 : List String := ["אבל", "הכא", "אמינא", "ליה", "נפק", "אזל", "ליה"]
def paragraph13 : List String := ["או", "דילמא", "ה\"נ", "מירתת", "דסבר", "השתא", "אתי", "ישראל", "וחזי", "לי"]
def paragraph14 : List String := ["א\"ל", "(משלי", "ט,", "ט)", "תן", "לחכם", "ויחכם", "עוד"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev concern1514 (excuse surprise : Bool) := !excuse || surprise
abbrev carry1514 (concern rented : Bool) := !concern || rented
def inPassage (p : Person) : Bool := [«rav»].contains p

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 3 = ["נפק", "אזל", "ליה"] ∧
     (words.drop 7).take 4 = ["או", "דילמא", "ה\"נ", "מירתת"]) ∧
    (concern1514 true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 5 = ["השתא", "אתי", "ישראל", "וחזי", "לי"] ∧
     (words.drop 21).take 4 = ["תן", "לחכם", "ויחכם", "עוד"]) ∧
    (carry1514 (concern1514 true true) r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AReplyAboutTheOuterCourtyard
