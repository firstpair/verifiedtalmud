import VerifiedTalmud.Catalog
/-! 40a:1. The flags record a visit and the sweeping and sprinkling of the floor. The story credits recovery to that care. This encodes Rabbi Akiva’s lesson within the story and makes no medical claim. -/
namespace Talmud.AkivaVisitsStudent
open Catalog

def words : List String := ["רב", "חלבו", "באיש", "לא", "איכא", "דקא", "אתי", "אמר", "להו", "לא", "כך", "היה", "מעשה", "בתלמיד", "אחד", "מתלמידי", "ר'", "עקיבא", "שחלה", "לא", "נכנסו", "חכמים", "לבקרו", "ונכנס", "ר'", "עקיבא", "לבקרו", "ובשביל", "שכיבדו", "וריבצו", "לפניו", "חיה", "א\"ל", "רבי", "החייתני", "יצא", "ר'", "עקיבא", "ודרש", "כל", "מי", "שאין", "מבקר", "חולים", "כאילו", "שופך", "דמים"]

abbrev lived (visited tended : Bool) := visited && tended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 1).take 1 = ["חלבו"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 1 = ["עקיבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 5 = ["ובשביל", "שכיבדו", "וריבצו", "לפניו", "חיה"]) ∧
    (lived true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 39).take 8 = ["כל", "מי", "שאין", "מבקר", "חולים", "כאילו", "שופך", "דמים"]) ∧
    (lived false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AkivaVisitsStudent
