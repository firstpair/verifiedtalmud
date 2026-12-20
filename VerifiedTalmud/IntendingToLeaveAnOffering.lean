import VerifiedTalmud.Catalog
/-! 36a:7, 36a:8, 36a:18. In Rabbi Elazar’s first account of Rabbi Yehuda, compare an actual overnight remainder with an intention to leave one. Hold all other possible defects absent. The overnight wording directly concerns leaving. Compare its reach with an argument also covering intent to remove. The question motivates looking for another rationale. Represent the two reports of Rabbi Yehuda on liability as differing over whether to include the southern slaughter itself. Keep the validity question separate. -/
namespace Talmud.IntendingToLeaveAnOffering
open Catalog

def paragraph7 : List String := ["א\"כ", "לימא", "קרא", "לא", "תותירו", "מאי", "לא", "יניח", "אם", "אינו", "ענין", "להינוח", "תנהו", "ענין", "למחשבת", "הינוח"]
def paragraph8 : List String := ["התינח", "להניח", "להוציא", "מאי", "איכא", "למימר"]
def paragraph18 : List String := ["וסבר", "ר'", "יהודה", "חטאת", "ששחטה", "בדרום"]
def context36ap3 : List String := ["גמ׳", "מ\"ט", "דרבי", "יהודה", "אמר", "רבי", "אלעזר", "תרי", "קראי", "כתיבי", "בנותר", "כתוב", "אחד", "אומר", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "וכתוב", "אחד", "אומר", "(ויקרא", "ז,", "טו)", "לא", "יניח", "ממנו", "עד", "בקר", "אם", "אינו", "ענין", "להניח", "תנהו", "לענין", "מחשבת", "הינוח"]
def context36ap9 : List String := ["ועוד", "טעמא", "דר'", "יהודה", "סברא", "הוא", "דתניא", "אמר", "להם", "רבי", "יהודה", "אי", "אתם", "מודים", "שאם", "הניחו", "למחר", "שהוא", "פסול", "אף", "חישב", "להניחו", "למחר", "פסול", "אלא", "טעמא", "דרבי", "יהודה", "סברא", "הוא", "וניפלוג", "נמי", "ר\"י", "בכולהו"]
def context36bp1 : List String := ["יהא", "חייב"]
def context36bp2 : List String := ["והתניא", "רבי", "יהודה", "אומר", "יכול", "חטאת", "ששחטה", "בדרום", "יהא", "חייב", "ת\"ל", "(דברים", "יז", "א)", "\"לא", "תזבח", "לה'", "אלהיך", "שור", "ושה", "וגו'", "כל", "דבר", "רע\"", "על", "דבר", "רע", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "על", "חטאת", "ששחטה", "בדרום", "תרי", "תנאי", "אליבא", "דרבי", "יהודה"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph18

def extended (actual planned : Bool) := actual || planned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 1 = ["יהודה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context36ap3.drop 5).take 2 = ["רבי", "אלעזר"]) else
  false

theorem aSecondFormulation (a p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context36ap3.drop 7).take 4 = ["תרי", "קראי", "כתיבי", "בנותר"] ∧
     (words.drop 5).take 3 = ["מאי", "לא", "יניח"] ∧
     (words.drop 12).take 4 = ["תנהו", "ענין", "למחשבת", "הינוח"]) ∧
    (extended a p ≠ a ↔ a = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem leavingOrRemoving (leave remove : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context36ap9.drop 24).take 6 = ["אלא", "טעמא", "דרבי", "יהודה", "סברא", "הוא"] ∧
     (words.drop 18).take 4 = ["להוציא", "מאי", "איכא", "למימר"]) ∧
    (extended leave remove ≠ leave ↔ leave = false ∧ remove = true) := by
  refine ⟨by decide, ?_⟩
  cases leave <;> cases remove <;> decide

theorem slaughterInTheSouth (badIntent south : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context36bp1.drop 0).take 2 = ["יהא", "חייב"] ∧
     (context36bp2.drop 36).take 5 = ["תרי", "תנאי", "אליבא", "דרבי", "יהודה"] ∧
     (words.drop 25).take 3 = ["חטאת", "ששחטה", "בדרום"]) ∧
    (extended badIntent south ≠ badIntent ↔ badIntent = false ∧ south = true) := by
  refine ⟨by decide, ?_⟩
  cases badIntent <;> cases south <;> decide

end Talmud.IntendingToLeaveAnOffering
