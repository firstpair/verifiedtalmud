import VerifiedTalmud.Catalog
/-! 102b:15–16. The first flag is Rabbi Eliezer’s view, the second that the knot prepares a mitzva. The baraita says one did not tie a broken string but made a bow, which on this answer is the view of the Rabbis. Rabbi Eliezer holds that preparations for a mitzva override Shabbat, so one ties the string; the Rabbis allow only a bow. Rabbi Eliezer is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.BrokenHarpStringInTheTemple
open Catalog

def paragraph15 : List String := ["גמ׳", "ורמינהו", "נימת", "כנור", "שנפסקה", "לא", "היה", "קושרה", "אלא", "עונבה", "לא", "קשיא", "הא", "רבנן", "והא", "ר'", "אליעזר"]
def paragraph16 : List String := ["לרבי", "אליעזר", "דאמר", "מכשירי", "מצוה", "דוחין", "את", "השבת", "קושרה", "לרבנן", "דאמרי", "אין", "דוחין", "עונבה"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayTie (eliezerView preparesMitzva : Bool) : Bool := eliezerView && preparesMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 8 = ["נימת", "כנור", "שנפסקה", "לא", "היה", "קושרה", "אלא", "עונבה"]) ∧
    (mayTie false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 9 = ["לרבי", "אליעזר", "דאמר", "מכשירי", "מצוה", "דוחין", "את", "השבת", "קושרה"]) ∧
    (mayTie true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BrokenHarpStringInTheTemple
