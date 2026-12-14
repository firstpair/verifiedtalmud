import VerifiedTalmud.Catalog
/-! 6b:4–7. The first flag marks a bill from abroad, the second that the scribes there know to write it for her sake. Rabbi Evyatar wrote to Rav Ḥisda that bills from Babylonia need no declaration, which suggests the Babylonians were held to be expert. The first flag marks many travellers between the lands, the second that the bill must be ratified. Rabba holds with Rava that ratification is needed; since many travel back and forth, witnesses to the signatures are found. -/
namespace Talmud.BillsFromBabyloniaToTheLand
open Catalog

def paragraph4 : List String := ["אמר", "לו", "שתוק", "בני", "שתוק", "הואיל", "ויצא", "הדבר", "בהיתר", "יצא"]
def paragraph5 : List String := ["הא", "איהו", "נמי", "שלא", "תיזקק", "לעדים", "קאמר", "ליה", "לא", "סיימוה", "קמיה"]
def paragraph6 : List String := ["שלח", "ליה", "ר'", "אביתר", "לרב", "חסדא", "גיטין", "הבאים", "משם", "לכאן", "אין", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "לימא", "קסבר", "לפי", "שאין", "בקיאין", "לשמה", "והני", "גמירי"]
def paragraph7 : List String := ["ותסברא", "והא", "רבה", "אית", "ליה", "דרבא", "אלא", "דכ\"ע", "בעינן", "לקיימו", "וכיון", "דאיכא", "רבים", "דסלקי", "ונחתי", "מישכח", "שכיחי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev needsDeclaration (fromAbroad expertInLishma : Bool) := fromAbroad && !expertInLishma
abbrev witnessesFound (manyTravel needRatify : Bool) := manyTravel || !needRatify

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aviyatar» then decide ((words.drop 23).take 2 = ["ר'", "אביתר"]) else
  if p = «rav-chisda» then decide ((words.drop 25).take 2 = ["לרב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 47).take 2 = ["והא", "רבה"]) else
  if p = «rava» then decide ((words.drop 51).take 1 = ["דרבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-aviyatar» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 7 = ["אין", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם"]) ∧
    (needsDeclaration true true = false ∧ needsDeclaration true false = true ∧ needsDeclaration false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-aviyatar» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 58).take 3 = ["רבים", "דסלקי", "ונחתי"]) ∧
    (witnessesFound true r = true ∧ witnessesFound false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BillsFromBabyloniaToTheLand
