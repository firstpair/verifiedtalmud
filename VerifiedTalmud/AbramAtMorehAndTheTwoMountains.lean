import VerifiedTalmud.Catalog
/-! 32a:10–12. The explicit Shechem in Genesis supplies the location for the parallel phrase in Deuteronomy. The two positions follow the source of the comparison and its application. The direction changes from Gerizim to Ebal. Both groups of six tribes respond Amen in either orientation. -/
namespace Talmud.AbramAtMorehAndTheTwoMountains
open Catalog

def paragraph10 : List String := ["ברכות", "וקללות", "כיצד", "כיון", "שעברו", "ישראל", "את", "הירדן", "ובאו", "אל", "הר", "גריזים", "ואל", "הר", "עיבל", "שבשומרון", "שבצד", "שכם", "שבאצל", "אלוני", "מורה", "שנאמר", "(דברים", "יא,", "ל)", "הלא", "המה", "בעבר", "הירדן", "וגו'", "ולהלן", "הוא", "אומר", "(בראשית", "יב,", "ו)", "ויעבר", "אברם", "בארץ", "עד", "מקום", "שכם", "עד", "אלון", "מורה", "מה", "אלון", "מורה", "האמור", "להלן", "שכם", "אף", "אלון", "מורה", "האמור", "כאן", "שכם"]
def paragraph11 : List String := ["ששה", "שבטים", "עלו", "ראש", "הר", "גריזים", "וששה", "שבטים", "עלו", "לראש", "הר", "עיבל", "והכהנים", "והלוים", "והארון", "עומדים", "למטה", "באמצע", "הכהנים", "מקיפין", "את", "הארון", "והלוים", "את", "הכהנים", "וכל", "ישראל", "מכאן", "ומכאן", "שנאמר", "(יהושע", "ח,", "לג)", "וכל", "בני", "ישראל", "וזקניו", "ושוטריו", "ושופטיו", "עומדים", "מזה", "ומזה", "לארון", "וגו'"]
def paragraph12 : List String := ["הפכו", "פניהם", "כלפי", "הר", "גריזים", "ופתחו", "בברכה", "ברוך", "האיש", "אשר", "לא", "יעשה", "פסל", "ומסכה", "ואלו", "ואלו", "עונין", "אמן", "הפכו", "פניהם", "כלפי", "הר", "עיבל", "ופתחו", "בקללה", "(דברים", "כז,", "טו)", "ארור", "האיש", "אשר", "יעשה", "פסל", "ומסכה", "ואלו", "ואלו", "עונין", "אמן", "עד", "שגומרין", "ברכות", "וקללות"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sites := ["Shechem","Shechem"]
abbrev ceremony (blessing : Bool) := (if blessing then "Gerizim" else "Ebal",6+6,"Amen")

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 37).take 1 = ["אברם"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 36).take 9 = ["ויעבר", "אברם", "בארץ", "עד", "מקום", "שכם", "עד", "אלון", "מורה"] ∧
     (words.drop 51).take 6 = ["אף", "אלון", "מורה", "האמור", "כאן", "שכם"]) ∧
    (sites.head? = some "Shechem" ∧ sites.head? = sites.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 57).take 6 = ["ששה", "שבטים", "עלו", "ראש", "הר", "גריזים"] ∧
     (words.drop 63).take 6 = ["וששה", "שבטים", "עלו", "לראש", "הר", "עיבל"] ∧
     (words.drop 115).take 4 = ["ואלו", "ואלו", "עונין", "אמן"]) ∧
    ((ceremony b).2 = (12,"Amen") ∧ (ceremony b).1 ≠ (ceremony (!b)).1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AbramAtMorehAndTheTwoMountains
