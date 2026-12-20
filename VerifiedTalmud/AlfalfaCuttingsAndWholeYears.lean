import VerifiedTalmud.Catalog
/-! 28b:9, 28b:12. Mark the repeated trimming within thirty days as irregular, the three monthly harvests as normal. Rabbi Yishmael’s harvest test distinguishes those cases at the very same count. Use twelve months per year in this comparison. Three normal monthly yields satisfy the proposed harvest test but fall short of the Rabbis’ three years. Rav Yosef offers the next derivation. -/
namespace Talmud.AlfalfaCuttingsAndWholeYears
open Catalog

def paragraph9 : List String := ["אכלה", "תלתא", "פירי", "בתלתין", "יומי", "כגון", "אספסתא", "ליהוי", "חזקה", "היכי", "דמי", "דקדיח", "ואכלה", "דקדיח", "ואכלה", "התם", "משמט", "הוא", "דקא", "שמיט", "ואכיל"]
def paragraph12 : List String := ["לרבנן", "מאי"]
def context28bp11 : List String := ["דתנן", "רבי", "ישמעאל", "אומר", "בד\"א", "בשדה", "הלבן", "אבל", "בשדה", "אילן", "כנס", "את", "תבואתו", "ומסק", "את", "זיתיו", "וכנס", "את", "קייצו", "הרי", "אלו", "ג'", "שנים"]
def context28bp10 : List String := ["אכלה", "תלתא", "פירי", "בתלתא", "ירחי", "כגון", "אספסתא", "ליהוי", "חזקה", "מאן", "הולכי", "אושא", "ר'", "ישמעאל", "לר'", "ישמעאל", "הכי", "נמי"]
def context28bp13 : List String := ["אמר", "רב", "יוסף", "קרא", "כתיב", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "וכתוב", "בספר", "וחתום", "שהרי", "נביא", "עומד", "בעשר", "ומזהיר", "על", "אחת", "עשרה"]
def words : List String := paragraph9 ++ paragraph12

def harvestTest (cuts : Nat) (normal : Bool) := normal && decide (3 ≤ cuts)
def yearTest (months : Nat) := decide (36 ≤ months)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context28bp11.drop 1).take 3 = ["רבי", "ישמעאל", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context28bp13.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem seizing :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context28bp10.drop 0).take 5 = ["אכלה", "תלתא", "פירי", "בתלתא", "ירחי"] ∧
     (words.drop 0).take 5 = ["אכלה", "תלתא", "פירי", "בתלתין", "יומי"] ∧
     (words.drop 15).take 6 = ["התם", "משמט", "הוא", "דקא", "שמיט", "ואכיל"]) ∧
    (harvestTest 3 false = false ∧ harvestTest 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem differentClock :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 2 = ["לרבנן", "מאי"]) ∧
    (harvestTest 3 true ≠ yearTest 3 ∧ yearTest 36 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlfalfaCuttingsAndWholeYears
