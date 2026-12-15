import VerifiedTalmud.Catalog
/-! 35a:6–8. Rabbi Ḥanina from Isaiah 1:21, “righteousness lodged in her”; Rava from Isaiah 1:17, “praise the judge who delays his verdict”. The function returns the verse number in Isaiah 1. Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. Rabbi Elazar in Rabbi Yitzḥak’s name: it is as if one spilled blood; this applies to bread and dates, not to money, wheat or barley. The flags mark leaving it overnight and food that is eaten at once. -/
namespace Talmud.CharityLeftOvernightOnAFast
open Catalog

def paragraph6 : List String := ["א\"ר", "חנינא", "דאמר", "קרא", "(ישעיהו", "א,", "כא)", "מלאתי", "משפט", "צדק", "ילין", "בה", "ועתה", "מרצחים", "ורבא", "אמר", "מהכא", "(ישעיהו", "א,", "יז)", "אשרו", "חמוץ", "אשרו", "דיין", "שמחמץ", "את", "דינו"]
def paragraph7 : List String := ["ואידך", "אשרו", "חמוץ", "ולא", "חומץ", "ואידך", "האי", "מלאתי", "משפט", "מאי", "עביד", "ליה"]
def paragraph8 : List String := ["כדר'", "אלעזר", "אמר", "ר'", "יצחק", "דא\"ר", "אלעזר", "אמר", "רבי", "יצחק", "כל", "תענית", "שמלינין", "בו", "את", "הצדקה", "כאילו", "שופך", "דמים", "שנאמר", "מלאתי", "משפט", "צדק", "וגו'", "וה\"מ", "בריפתא", "ותמרי", "אבל", "בזוזי", "חיטי", "ושערי", "לית", "לן", "בה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev verseOf (p : Person) : Nat := if p = «rabbi-chanina-b-chama» then 21 else if p = «rava» then 17 else 0
abbrev bloodshed (leftOvernight perishable : Bool) : Bool := leftOvernight && perishable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["חנינא", "דאמר"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["ורבא", "אמר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 45).take 4 = ["אלעזר", "אמר", "רבי", "יצחק"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 46).take 4 = ["אמר", "רבי", "יצחק", "כל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 5 = ["מלאתי", "משפט", "צדק", "ילין", "בה"]) ∧
    (verseOf «rabbi-chanina-b-chama» = 21 ∧ verseOf «rava» = 17) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 63).take 3 = ["וה\"מ", "בריפתא", "ותמרי"]) ∧
    (bloodshed true p = p ∧ bloodshed false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CharityLeftOvernightOnAFast
