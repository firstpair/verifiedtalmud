import VerifiedTalmud.Catalog
/-! 27a:7–8. The first flag says the person is a Torah scholar, the second that he is full of mitzvot as a pomegranate. Torah scholars are spared by inference from the salamander. Rabbi Abbahu quotes ר"א, rendered Rabbi Elazar, who is left unnamed because the abbreviation is not settled here. A coating of a dinar’s thickness lasted years in the fire, so the sinners of Israel, full of mitzvot, are spared too; only one with neither is not. -/
namespace Talmud.GehennaAndTheGoldenAltarCoating
open Catalog

def paragraph7 : List String := ["א\"ר", "אבהו", "אמר", "ר\"א", "ת\"ח", "אין", "אור", "של", "גיהנם", "שולטת", "בהן", "ק\"ו", "מסלמנדרא", "ומה", "סלמנדרא", "שתולדת", "אש", "היא", "הסך", "מדמה", "אין", "אור", "שולטת", "בו", "ת\"ח", "שכל", "גופן", "אש", "דכתיב", "(ירמיהו", "כג,", "כט)", "הלא", "כה", "דברי", "כאש", "נאם", "ה'", "על", "אחת", "כמה", "וכמה"]
def paragraph8 : List String := ["אמר", "ריש", "לקיש", "אין", "אור", "של", "גיהנם", "שולטת", "בפושעי", "ישראל", "קל", "וחומר", "ממזבח", "הזהב", "מה", "מזבח", "הזהב", "שאין", "עליו", "אלא", "כעובי", "דינר", "זהב", "כמה", "שנים", "אין", "האור", "שולטת", "בו", "פושעי", "ישראל", "שמלאין", "מצות", "כרמון", "דכתיב", "(שיר", "השירים", "ד,", "ג)", "כפלח", "הרמון", "רקתך", "אל", "תקרי", "רקתך", "אלא", "רקנין", "שבך", "על", "אחת", "כמה", "וכמה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev spared (scholar fullOfMitzvot : Bool) : Bool := scholar || fullOfMitzvot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["אבהו", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 42).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 6 = ["אין", "אור", "של", "גיהנם", "שולטת", "בהן"]) ∧
    (spared true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 2 = ["ממזבח", "הזהב"]) ∧
    (spared false true = true ∧ spared false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GehennaAndTheGoldenAltarCoating
