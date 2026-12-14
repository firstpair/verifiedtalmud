import VerifiedTalmud.Catalog
/-! 59b:9–10. He says: until now I hid from you in the courtyard; now I must hide from you in the house as well. The flags mark a shared courtyard and a new exposure; a stranger’s courtyard is covered a fortiori. Rabbi Yishmael bar Rabbi Yosei held that the man had established a right; Rabbi Ḥiyya told him: you toiled and opened, toil and close. The function says whether the window stays under each judge. -/
namespace Talmud.WindowIntoThePartnersCourtyard
open Catalog

def paragraph9 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "לחצר", "חברו", "דלא", "אבל", "לחצר", "השותפין", "דא\"ל", "סוף", "סוף", "הא", "קא", "בעית", "אצטנועי", "מינאי", "בחצר", "קא", "משמע", "לן", "דאמר", "ליה", "עד", "האידנא", "בחצר", "הוה", "בעינא", "אצטנועי", "מינך", "השתא", "אפילו", "בבית", "נמי", "בעינא", "אצטנועי", "מינך"]
def paragraph10 : List String := ["תנו", "רבנן", "מעשה", "באדם", "אחד", "שפתח", "חלוניו", "לחצר", "השותפין", "ובא", "לפני", "ר'", "ישמעאל", "בר", "רבי", "יוסי", "אמר", "לו", "החזקת", "בני", "החזקת", "ובא", "לפני", "רבי", "חייא", "אמר", "יגעת", "ופתחת", "יגע", "וסתום"]

def words : List String := paragraph9 ++ paragraph10
abbrev partnerMayObject (sharesCourtyard newExposure : Bool) : Bool := !sharesCourtyard || newExposure
abbrev windowStays (judge : Person) : Bool := decide (judge = «rabbi-yishmael-b-yose»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 51).take 4 = ["ישמעאל", "בר", "רבי", "יוסי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 62).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 32).take 7 = ["השתא", "אפילו", "בבית", "נמי", "בעינא", "אצטנועי", "מינך"]) ∧
    (partnerMayObject true true = true ∧ partnerMayObject false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 65).take 4 = ["יגעת", "ופתחת", "יגע", "וסתום"]) ∧
    (windowStays «rabbi-yishmael-b-yose» = true ∧ windowStays «rabbi-chiyya» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindowIntoThePartnersCourtyard
