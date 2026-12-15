import VerifiedTalmud.Catalog
/-! 69b:7–9. Rabbi Meir does not argue a fortiori; he found a verse and expounded it. The note takes Rabbi Yosei son of Rabbi Avin as the catalog’s Rebbi Yose bar Abun; the flags say a verse was found and that an a fortiori argument was made. Rabbi Meir appears only as the abbreviation ר״מ and is left unnamed. The first flag is the act that renders it fit to eat (slaughter, or pinching for a bird offering), the second that it is a tereifa. As with an animal, the act that renders it fit purifies it even when it is a tereifa. -/
namespace Talmud.BirdLawFoundInAVerse
open Catalog

def paragraph7 : List String := ["א\"ר", "יוסי", "ברבי", "אבין", "ר\"מ", "קרא", "אשכח", "וקדרש"]
def paragraph8 : List String := ["(ויקרא", "יא,", "מו)", "זאת", "תורת", "הבהמה", "והעוף", "וכי", "באיזו", "תורה", "שוותה", "בהמה", "לעוף", "ועוף", "לבהמה", "בהמה", "מטמאה", "במגע", "ובמשא", "עוף", "אינו", "מטמא", "במגע", "ובמשא", "עוף", "מטמא", "בגדים", "אבית", "הבליעה", "בהמה", "אינה", "מטמאה", "בגדים", "אבית", "הבליעה"]
def paragraph9 : List String := ["אלא", "לומר", "לך", "מה", "בהמה", "דבר", "שמכשירה", "לאכילה", "מטהר", "טריפתה", "מטומאתה", "אף", "עוף", "דבר", "שמכשיר", "באכילה", "מטהר", "טריפתו", "מטומאתו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev purified (fitnessAct treifa : Bool) : Bool := fitnessAct
abbrev fromVerse (foundVerse aFortiori : Bool) : Bool := foundVerse
abbrev explainer : Person := «rebbi-yose-b-rebbu-abun»

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 3 = ["יוסי", "ברבי", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 5).take 3 = ["קרא", "אשכח", "וקדרש"]) ∧
    (explainer = «rebbi-yose-b-rebbu-abun» ∧ fromVerse true false = true ∧ fromVerse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 48).take 6 = ["דבר", "שמכשירה", "לאכילה", "מטהר", "טריפתה", "מטומאתה"]) ∧
    (purified true t = true ∧ purified false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BirdLawFoundInAVerse
