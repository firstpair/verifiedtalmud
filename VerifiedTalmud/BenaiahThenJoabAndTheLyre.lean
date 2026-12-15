import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:2–3. The list gives the order of the verse’s officers after Ahithophel: Benaiah over the Kereti and Peleti (the Sanhedrin), and after that Joab the king’s general. The flag selects the second version of the attribution. One version names Rabbi Yitzḥak son of Rav Adda (catalog: Rabbi Yitzḥak bar Adda), the other Rabbi Yitzḥak bar Avudimi (catalog: Rav Yitzḥak bar Avudimi). -/
namespace Talmud.BenaiahThenJoabAndTheLyre
open Catalog

def paragraph2 : List String := ["וכן", "הוא", "אומר", "(דברי", "הימים", "א", "יח,", "יז)", "ובניהו", "בן", "יהוידע", "על", "הכרתי", "ועל", "הפלתי", "ולמה", "נקרא", "שמן", "כרתי", "ופלתי", "כרתי", "שכורתין", "דבריהן", "ופלתי", "שמופלאין", "מעשיהן", "ואחר", "כך", "שר", "הצבא", "למלך", "יואב"]
def paragraph3 : List String := ["א\"ר", "יצחק", "בריה", "דרב", "אדא", "ואמרי", "לה", "א\"ר", "יצחק", "בר", "אבודימי", "מאי", "קרא", "(תהלים", "נז,", "ט)", "עורה", "כבודי", "עורה", "הנבל", "וכנור", "אעירה", "שחר:"]

def words : List String := paragraph2 ++ paragraph3
def counsel : List Person := [«beniyahu», «yoav»]
def speakerOf (secondVersion : Bool) : Person := if secondVersion then «rav-yitzhak-b-avudimi» else «rabbi-yitzhak-b-adda»

def inPassage (p : Person) : Bool :=
  if p = «beniyahu» then decide ((words.drop 8).take 3 = ["ובניהו", "בן", "יהוידע"]) else
  if p = «yoav» then decide ((words.drop 31).take 1 = ["יואב"]) else
  if p = «rabbi-yitzhak-b-adda» then decide ((words.drop 33).take 4 = ["יצחק", "בריה", "דרב", "אדא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 40).take 3 = ["יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase  :
    (inPassage «beniyahu» = true ∧
     inPassage «yoav» = true ∧
     inPassage «rabbi-yitzhak-b-adda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 26).take 6 = ["ואחר", "כך", "שר", "הצבא", "למלך", "יואב"]) ∧
    (counsel.head? = some «beniyahu» ∧ counsel.getLast? = some «yoav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «beniyahu» = true ∧
     inPassage «yoav» = true ∧
     inPassage «rabbi-yitzhak-b-adda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 32).take 11 = ["א\"ר", "יצחק", "בריה", "דרב", "אדא", "ואמרי", "לה", "א\"ר", "יצחק", "בר", "אבודימי"]) ∧
    (speakerOf false = «rabbi-yitzhak-b-adda» ∧ speakerOf true = «rav-yitzhak-b-avudimi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenaiahThenJoabAndTheLyre
