import VerifiedTalmud.Catalog
/-! 17a:15–16. Compare the departure formula and the words introducing the second attribution. Keep both alternatives in each report. Compare the opening wish in the first report with the beginning of the Psalm excerpt in the second. -/
namespace Talmud.TwoFarewellsAndTheirAlternativeSettings
open Catalog

def paragraph15 : List String := ["כי", "הוו", "מפטרי", "רבנן", "מבי", "ר'", "אמי", "ואמרי", "לה", "מבי", "ר'", "חנינא", "אמרי", "ליה", "הכי", "עולמך", "תראה", "בחייך", "ואחריתך", "לחיי", "העולם", "הבא", "ותקותך", "לדור", "דורים", "לבך", "יהגה", "תבונה", "פיך", "ידבר", "חכמות", "ולשונך", "ירחיש", "רננות", "עפעפיך", "יישירו", "נגדך", "עיניך", "יאירו", "במאור", "תורה", "ופניך", "יזהירו", "כזוהר", "הרקיע", "שפתותיך", "יביעו", "דעת", "וכליותיך", "תעלוזנה", "מישרים", "ופעמיך", "ירוצו", "לשמוע", "דברי", "עתיק", "יומין."]
def paragraph16 : List String := ["כי", "הוו", "מפטרי", "רבנן", "מבי", "רב", "חסדא", "ואמרי", "לה", "מבי", "ר'", "שמואל", "בר", "נחמני", "אמרו", "ליה", "הכי", "(תהלים", "קמד,", "יד)", "אלופינו", "מסובלים", "וגו'"]

def words : List String := paragraph15 ++ paragraph16
abbrev openings (p : List String) := p.take 5
abbrev alternatives (p : List String) := (p.drop 7).take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 2 = ["ר'", "חנינא"]) else
  if p = «rav-chisda» then decide ((words.drop 62).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 67).take 4 = ["ר'", "שמואל", "בר", "נחמני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 0).take 12 = ["כי", "הוו", "מפטרי", "רבנן", "מבי", "ר'", "אמי", "ואמרי", "לה", "מבי", "ר'", "חנינא"] ∧
     (words.drop 57).take 14 = ["כי", "הוו", "מפטרי", "רבנן", "מבי", "רב", "חסדא", "ואמרי", "לה", "מבי", "ר'", "שמואל", "בר", "נחמני"]) ∧
    (openings paragraph15 = openings paragraph16 ∧ alternatives paragraph15 = ["ואמרי","לה","מבי"] ∧ alternatives paragraph16 = alternatives paragraph15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 15).take 3 = ["עולמך", "תראה", "בחייך"] ∧
     (words.drop 77).take 3 = ["אלופינו", "מסובלים", "וגו'"]) ∧
    ((paragraph15.drop 15).take 3 = ["עולמך","תראה","בחייך"] ∧ paragraph16.reverse.take 2 = ["וגו\u0027","מסובלים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFarewellsAndTheirAlternativeSettings
