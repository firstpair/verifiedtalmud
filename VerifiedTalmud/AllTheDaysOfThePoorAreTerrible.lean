import VerifiedTalmud.Catalog
/-! 100b:13. The first flag says the person masters Mishna, the second that he studies Talmud. Rabbi Zeira says in Rav’s name that they are the masters of Talmud, who toil over contradictions. The masters of Mishna, whose study is settled. -/
namespace Talmud.AllTheDaysOfThePoorAreTerrible
open Catalog

def words : List String := ["אמר", "ר'", "זירא", "אמר", "רב", "מאי", "דכתיב", "(משלי", "טו,", "טו)", "כל", "ימי", "עני", "רעים", "אלו", "בעלי", "תלמוד", "וטוב", "לב", "משתה", "תמיד", "אלו", "בעלי", "משנה"]

abbrev alwaysFeast (mishnaScholar talmudScholar : Bool) : Bool := mishnaScholar && !talmudScholar

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 7 = ["כל", "ימי", "עני", "רעים", "אלו", "בעלי", "תלמוד"]) ∧
    (alwaysFeast m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 7 = ["וטוב", "לב", "משתה", "תמיד", "אלו", "בעלי", "משנה"]) ∧
    (alwaysFeast true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AllTheDaysOfThePoorAreTerrible
