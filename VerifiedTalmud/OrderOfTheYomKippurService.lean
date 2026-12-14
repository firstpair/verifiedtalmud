import VerifiedTalmud.Catalog
/-! 60a:11–12. The first flag selects Rabbi Neḥemya’s view, the second says the rite is done in white garments, the third that it is done inside. For Rabbi Yehuda, order is indispensable only for rites in white garments inside the Sanctuary. The flags are as in the first theorem. For Rabbi Neḥemya, order is indispensable for every rite in white garments, inside or outside; rites in golden garments outside stand if done out of order. Rabbi Yoḥanan says both derive this from one verse. -/
namespace Talmud.OrderOfTheYomKippurService
open Catalog

def paragraph11 : List String := ["גמ׳", "ת\"ר", "כל", "מעשה", "יוה\"כ", "האמור", "על", "הסדר", "אם", "הקדים", "מעשה", "לחבירו", "לא", "עשה", "כלום", "א\"ר", "יהודה", "אימתי", "בדברים", "הנעשין", "בבגדי", "לבן", "מבפנים", "אבל", "דברים", "הנעשין", "בבגדי", "לבן", "מבחוץ", "אם", "הקדים", "מעשה", "לחבירו", "מה", "שעשה", "עשוי"]
def paragraph12 : List String := ["רבי", "נחמיה", "אומר", "בד\"א", "בדברים", "הנעשים", "בבגדי", "לבן", "בין", "מבפנים", "בין", "מבחוץ", "אבל", "בדברים", "הנעשים", "בבגדי", "זהב", "מבחוץ", "מה", "שעשה", "עשוי", "אמר", "ר'", "יוחנן", "ושניהם", "מקרא", "אחד", "דרשו", "(ויקרא", "טז,", "לד)", "והיתה", "זאת", "לכם", "לחוקת", "עולם", "אחת", "בשנה"]

def words : List String := paragraph11 ++ paragraph12
abbrev orderIndispensable (nehemiahView whiteGarments inside : Bool) := whiteGarments && (nehemiahView || inside)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 3 = ["א\"ר", "יהודה", "אימתי"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 36).take 4 = ["רבי", "נחמיה", "אומר", "בד\"א"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 4 = ["אמר", "ר'", "יוחנן", "ושניהם"]) else
  false

theorem textualCase (w i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 6 = ["אימתי", "בדברים", "הנעשין", "בבגדי", "לבן", "מבפנים"]) ∧
    (orderIndispensable false w i = true ↔ w = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

theorem consequence (n w i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 8 = ["בדברים", "הנעשים", "בבגדי", "לבן", "בין", "מבפנים", "בין", "מבחוץ"]) ∧
    (orderIndispensable n w i = true ↔ w = true ∧ (n = true ∨ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> cases i <;> decide

end Talmud.OrderOfTheYomKippurService
