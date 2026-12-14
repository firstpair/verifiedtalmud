import VerifiedTalmud.Catalog
/-! 86b:1–2. The first flag marks a wife who married another, whom the Torah forbids her first husband to take back; the second marks repentance, through which God still says “return to Me.” The first flag marks the redeemer’s coming to Zion; the second the returners from sin. Rabbi Yonatan, written א״ר יונתן, is left unnamed because the catalog’s rabbi-yonatan conflates the Tanna and the Amora. -/
namespace Talmud.RepentanceOverridesAndRedeems
open Catalog

def paragraph1 : List String := ["אמר", "ר'", "יוחנן", "גדולה", "תשובה", "שדוחה", "את", "לא", "תעשה", "שבתורה", "שנאמר", "(ירמיהו", "ג,", "א)", "לאמר", "הן", "ישלח", "איש", "את", "אשתו", "והלכה", "מאתו", "והיתה", "לאיש", "אחר", "הישוב", "אליה", "עוד", "הלא", "חנוף", "תחנף", "הארץ", "ההיא", "ואת", "זנית", "רעים", "רבים", "ושוב", "אלי", "נאם", "ה'"]
def paragraph2 : List String := ["א\"ר", "יונתן", "גדולה", "תשובה", "(שמקרבת)", "את", "הגאולה", "שנאמר", "(ישעיהו", "נט,", "כ)", "ובא", "לציון", "גואל", "ולשבי", "פשע", "ביעקב", "מה", "טעם", "ובא", "לציון", "גואל", "משום", "דשבי", "פשע", "ביעקב"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayReturn (remarriedToAnother repentant : Bool) := !remarriedToAnother || repentant
abbrev redeemerComes (toZion returnersFromSin : Bool) := toZion && returnersFromSin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["ר'", "יוחנן", "גדולה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["ואת", "זנית", "רעים", "רבים", "ושוב", "אלי"]) ∧
    (mayReturn true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 60).take 7 = ["ובא", "לציון", "גואל", "משום", "דשבי", "פשע", "ביעקב"]) ∧
    (redeemerComes true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RepentanceOverridesAndRedeems
