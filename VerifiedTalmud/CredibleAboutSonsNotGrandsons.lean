import VerifiedTalmud.Catalog
/-! 47a:10–11. A man is believed to disqualify his sons (generation 1) but not his grandsons (generation 2). Ravina is taken as the earlier Ravina, contemporary of Rav Naḥman bar Yitzḥak. Through Rabbi Ḥiyya bar Abba, Rabbi Yoḥanan says a “minor” with children counts as an adult and an adult without children as a minor; so belief about a son depends only on whether the son has children, as in Ravina’s rule. -/
namespace Talmud.CredibleAboutSonsNotGrandsons
open Catalog

def paragraph10 : List String := ["א\"ר", "נחמן", "בר", "יצחק", "ה\"ק", "ליה", "לדבריך", "עובד", "כוכבים", "אתה", "ואין", "עדות", "לעובד", "כוכבים", "רבינא", "אמר", "הכי", "קאמר", "ליה", "יש", "לך", "בנים", "הן", "יש", "לך", "בני", "בנים", "הן", "א\"ל", "נאמן", "אתה", "לפסול", "בניך", "ואי", "אתה", "נאמן", "לפסול", "בני", "בניך"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "ר'", "יהודה", "אומר", "נאמן", "אדם", "לומר", "על", "בנו", "קטן", "ואין", "נאמן", "על", "בנו", "גדול", "ואמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לא", "קטן", "קטן", "ממש", "ולא", "גדול", "גדול", "ממש", "אלא", "קטן", "ויש", "לו", "בנים", "זהו", "גדול", "גדול", "ואין", "לו", "בנים", "זהו", "קטן"]

def words : List String := paragraph10 ++ paragraph11
abbrev credible (generation : Nat) : Bool := decide (generation ≤ 1)
abbrev credibleAboutSon (sonHasChildren : Bool) : Bool := credible (if sonHasChildren then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «ravina-(i)» then decide ((words.drop 14).take 1 = ["רבינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 1 = ["יהודה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 58).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 62).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 10 = ["נאמן", "אתה", "לפסול", "בניך", "ואי", "אתה", "נאמן", "לפסול", "בני", "בניך"]) ∧
    (credible 1 = true ∧ credible 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 71).take 7 = ["אלא", "קטן", "ויש", "לו", "בנים", "זהו", "גדול"]) ∧
    (credibleAboutSon h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CredibleAboutSonsNotGrandsons
