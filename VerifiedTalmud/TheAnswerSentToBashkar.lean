import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CanopyHopsAndTheFestivalDead
/-! 139a:21. The questions were addressed to Levi. The earlier record describes Shmuel entrusting the reply to Rav Menashya. Here the restricted answer covers both groups on both days. Rabbi Yehuda bar Sheilat reports Rabbi Asi’s case at Maon. Model the following distinction between days, permitting gentile attendance on either and Jewish attendance on the second. The local reply withholds both permissions. -/
namespace Talmud.TheAnswerSentToBashkar
open Catalog

def words : List String := ["מת", "שלח", "להו", "מת", "לא", "יתעסקו", "ביה", "לא", "יהודאין", "ולא", "ארמאין", "לא", "ביום", "טוב", "ראשון", "ולא", "ביום", "טוב", "שני"]
def context139ap15 : List String := ["שלחו", "ליה", "בני", "בשכר", "ללוי", "כילה", "מהו", "כשותא", "בכרמא", "מהו", "מת", "בי\"ט", "מהו"]
def context139ap16 : List String := ["אדאזיל", "נח", "נפשיה", "דלוי", "אמר", "שמואל", "לרב", "מנשיא", "אי", "חכימת", "שלח", "להו", "שלח", "להו", "כילה", "חזרנו", "על", "כל", "צידי", "כילה", "ולא", "מצינו", "לה", "צד", "היתר"]
def context139ap22 : List String := ["איני", "והאמר", "רבי", "יהודה", "בר", "שילת", "אמר", "רבי", "אסי", "עובדא", "הוה", "בבי", "כנישתא", "דמעון", "ביום", "טוב", "הסמוך", "לשבת"]
def context139bp1 : List String := ["ולא", "ידענא", "אי", "מלפניה", "אי", "מלאחריה", "ואתו", "לקמיה", "דרבי", "יוחנן", "ואמר", "להו", "יתעסקו", "ביה", "עממין"]
def context139bp2 : List String := ["ואמר", "רבא", "מת", "בי\"ט", "ראשון", "יתעסקו", "בו", "עממין", "ביום", "טוב", "שני", "יתעסקו", "בו", "ישראל", "ואפילו", "ביו\"ט", "שני", "של", "ראש", "השנה", "מה", "שאין", "כן", "בביצה", "לפי", "שאינן", "בני", "תורה:"]


def ordinary (second jewish : Bool) := second || !jewish
def answer (full second jewish : Bool) := full && ordinary second jewish

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((context139ap15.drop 4).take 1 = ["ללוי"]) else
  if p = «shmuel-(amora)» then decide ((context139ap16.drop 4).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-menashya» then decide ((context139ap16.drop 6).take 2 = ["לרב", "מנשיא"]) else
  if p = «rabbi-yehuda-bar-sheilat» then decide ((context139ap22.drop 2).take 4 = ["רבי", "יהודה", "בר", "שילת"]) else
  if p = «rabbi-asi-maon» then decide ((context139ap22.drop 7).take 2 = ["רבי", "אסי"]) else
  false

theorem specialResponse :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-menashya» = true ∧
     (words.drop 0).take 3 = ["מת", "שלח", "להו"] ∧
     (words.drop 7).take 12 = ["לא", "יהודאין", "ולא", "ארמאין", "לא", "ביום", "טוב", "ראשון", "ולא", "ביום", "טוב", "שני"]) ∧
    (CanopyHopsAndTheFestivalDead.paragraph16 = context139ap16 ∧ ∀ s j : Bool, answer false s j = false) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro s j
  rfl

theorem contrastWithTheReports (s j : Bool) :
    (inPassage «rav-menashya» = true ∧
     inPassage «rabbi-yehuda-bar-sheilat» = true ∧
     inPassage «rabbi-asi-maon» = true ∧
     (context139bp1.drop 12).take 3 = ["יתעסקו", "ביה", "עממין"] ∧
     (context139bp2.drop 3).take 11 = ["בי\"ט", "ראשון", "יתעסקו", "בו", "עממין", "ביום", "טוב", "שני", "יתעסקו", "בו", "ישראל"] ∧
     (context139bp2.drop 24).take 4 = ["לפי", "שאינן", "בני", "תורה:"] ∧
     (words.drop 4).take 3 = ["לא", "יתעסקו", "ביה"]) ∧
    (answer false s j ≠ answer true s j ↔ s = true ∨ j = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.TheAnswerSentToBashkar
