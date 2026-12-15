import VerifiedTalmud.Catalog
/-! 52b:28–29. All agree that bara means “created”; they differ over boreh, which for Beit Shammai means “will create” and for Beit Hillel also “created”. The first flag marks the form bara, the second Beit Hillel’s view. After objecting from verses where boreh means “created”, Rav Yosef says they differ over “light” or “lights”: for Beit Shammai there is one light in fire, for Beit Hillel many. The first flag marks Beit Hillel, the second the plural formula. -/
namespace Talmud.LightOrLightsOfTheFire
open Catalog

def paragraph28 : List String := ["אמר", "רבא", "בברא", "כ\"ע", "לא", "פליגי", "דברא", "משמע", "כי", "פליגי", "בבורא", "ב\"ש", "סברי", "בורא", "דעתיד", "למברא", "וב\"ה", "סברי", "בורא", "נמי", "דברא", "משמע"]
def paragraph29 : List String := ["מתיב", "רב", "יוסף", "(ישעיהו", "מה,", "ז)", "יוצר", "אור", "ובורא", "חשך", "(עמוס", "ד,", "יג)", "יוצר", "הרים", "ובורא", "רוח", "(ישעיהו", "מב,", "ה)", "בורא", "השמים", "ונוטיהם", "אלא", "א\"ר", "יוסף", "בברא", "ובורא", "כ\"ע", "לא", "פליגי", "דברא", "משמע", "כי", "פליגי", "במאור", "ומאורי", "דב\"ש", "סברי", "חדא", "נהורא", "איכא", "בנורא", "וב\"ה", "סברי", "טובא", "נהורי", "איכא", "בנורא", "תנ\"ה", "אמרו", "להם", "ב\"ה", "לב\"ש", "הרבה", "מאורות", "יש", "באור:"]

def words : List String := paragraph28 ++ paragraph29
abbrev meansPast (baraForm hillelView : Bool) : Bool := baraForm || hillelView
abbrev formulaFits (hillelView plural : Bool) : Bool := hillelView == plural

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 3 = ["מתיב", "רב", "יוסף"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 6 = ["בברא", "כ\"ע", "לא", "פליגי", "דברא", "משמע"]) ∧
    (meansPast true h = true ∧ meansPast false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 61).take 4 = ["חדא", "נהורא", "איכא", "בנורא"]) ∧
    (formulaFits true true = true ∧ formulaFits false false = true ∧ formulaFits h (!h) = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LightOrLightsOfTheFire
