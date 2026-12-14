import VerifiedTalmud.Catalog
/-! 102a:9–10. The flags mark another scholar and that he is compared with Jeroboam and Ahijah. Before them all scholars were like grass of the field. The flags mark that the people left the house of David and that the king they follow is a king of Israel. The kings of Israel will in turn be deceived. -/
namespace Talmud.SagesLikeGrassOfTheField
open Catalog

def paragraph9 : List String := ["מאי", "ושניהם", "לבדם", "בשדה", "אמר", "רב", "יהודה", "אמר", "רב", "שכל", "תלמידי", "חכמים", "דומין", "לפניהם", "כעשבי", "השדה", "ואיכא", "דאמר", "שכל", "טעמי", "תורה", "מגולין", "להם", "כשדה"]
def paragraph10 : List String := ["(מיכה", "א,", "יד)", "לכן", "תתני", "שלוחים", "על", "מורשת", "גת", "בתי", "אכזיב", "לאכזב", "למלכי", "ישראל", "אמר", "ר'", "חנינא", "בר", "פפא", "יצאה", "בת", "קול", "ואמרה", "להן", "מי", "שהרג", "את", "הפלשתי", "והוריש", "אתכם", "גת", "תתנו", "שילוחים", "לבניו", "בתי", "אכזיב", "לאכזב", "למלכי", "ישראל"]

def words : List String := paragraph9 ++ paragraph10
abbrev surpassed (otherScholar comparedToThem : Bool) : Bool := otherScholar && comparedToThem
abbrev forsaken (leftDavidsHouse kingOfIsrael : Bool) : Bool := leftDavidsHouse && kingOfIsrael

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 6 = ["אמר", "רב", "יהודה", "אמר", "רב", "שכל"]) else
  if p = «rav» then decide ((words.drop 6).take 4 = ["יהודה", "אמר", "רב", "שכל"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 38).take 6 = ["אמר", "ר'", "חנינא", "בר", "פפא", "יצאה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 9).take 7 = ["שכל", "תלמידי", "חכמים", "דומין", "לפניהם", "כעשבי", "השדה"]) ∧
    (surpassed true true = true ∧ surpassed s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 33).take 5 = ["בתי", "אכזיב", "לאכזב", "למלכי", "ישראל"]) ∧
    (forsaken true true = true ∧ forsaken false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SagesLikeGrassOfTheField
