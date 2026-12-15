import VerifiedTalmud.Catalog
/-! 51b:4–5. Abaye, and some say Rav Ḥisda, says it is the building of Herod; the first flag marks having seen it, the second having seen any other building, which does not count. The first flag marks that Herod wanted to plate it, the second that the Sages objected. They told him to leave it, as it looked better like the waves of the sea. -/
namespace Talmud.HerodsBuildingAndTheGold
open Catalog

def paragraph4 : List String := ["גמ׳", "ת\"ר", "מי", "שלא", "ראה", "שמחת", "בית", "השואבה", "לא", "ראה", "שמחה", "מימיו", "מי", "שלא", "ראה", "ירושלים", "בתפארתה", "לא", "ראה", "כרך", "נחמד", "מעולם", "מי", "שלא", "ראה", "בהמ\"ק", "בבנינו", "לא", "ראה", "בנין", "מפואר", "מעולם", "מאי", "היא", "אמר", "אביי", "ואיתימא", "רב", "חסדא", "זה", "בנין", "הורדוס"]
def paragraph5 : List String := ["במאי", "בניה", "אמר", "(רבא)", "באבני", "שישא", "ומרמרא", "איכא", "דאמרי", "באבני", "שישא", "כוחלא", "ומרמרא", "אפיק", "שפה", "ועייל", "שפה", "כי", "היכי", "דלקבל", "סידא", "סבר", "למשעיין", "בדהבא", "אמרו", "ליה", "רבנן", "שבקיה", "דהכי", "שפיר", "טפי", "דמיתחזי", "כאדותא", "דימא"]

def words : List String := paragraph4 ++ paragraph5
abbrev sawSplendid (sawTemple sawOther : Bool) : Bool := sawTemple || (sawOther && false)
abbrev gilded (wanted rabbisObjected : Bool) : Bool := wanted && !rabbisObjected

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 35).take 1 = ["אביי"]) else
  if p = «rav-chisda» then decide ((words.drop 38).take 1 = ["חסדא"]) else
  if p = «herod» then decide ((words.drop 41).take 1 = ["הורדוס"]) else
  false

theorem textualCase (t o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «herod» = true ∧
     (words.drop 39).take 3 = ["זה", "בנין", "הורדוס"]) ∧
    (sawSplendid t o = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

theorem consequence (w r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «herod» = true ∧
     (words.drop 63).take 7 = ["סבר", "למשעיין", "בדהבא", "אמרו", "ליה", "רבנן", "שבקיה"]) ∧
    (gilded w r = true ↔ w = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.HerodsBuildingAndTheGold
