import VerifiedTalmud.Catalog
/-! 124a:6–8. The first flag marks a vessel whose function is permitted, the second moving it for its own use. A vessel used for prohibited work moves only for its own use; Rava’s objection about “for its place” is not modeled. The flags are as before. Rabbi Neḥemya allows even a vessel of permitted use to be moved only for its own use. -/
namespace Talmud.MovingVesselsForThemselvesOrTheirPlace
open Catalog

def paragraph6 : List String := ["מתני׳", "כל", "הכלים", "ניטלין", "לצורך", "ושלא", "לצורך", "ר'", "נחמיה", "אומר", "אין", "ניטלין", "אלא", "לצורך:"]
def paragraph7 : List String := ["גמ׳", "מאי", "לצורך", "ומאי", "שלא", "לצורך"]
def paragraph8 : List String := ["אמר", "רבה", "לצורך", "דבר", "שמלאכתו", "להיתר", "לצורך", "גופו", "שלא", "לצורך", "דבר", "שמלאכתו", "להיתר", "לצורך", "מקומו", "ודבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "אין", "לצורך", "מקומו", "לא", "ואתא", "רבי", "נחמיה", "למימר", "ואפילו", "דבר", "שמלאכתו", "להיתר", "לצורך", "גופו", "אין", "לצורך", "מקומו", "לא", "אמר", "ליה", "רבא", "לצורך", "מקומו", "שלא", "לצורך", "קרית", "ליה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev movableFirstTanna (permittedUse forItself : Bool) := permittedUse || forItself
abbrev movableNehemiah (permittedUse forItself : Bool) := permittedUse && forItself

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 3 = ["אמר", "רבה", "לצורך"]) else
  if p = «rava» then decide ((words.drop 58).take 3 = ["אמר", "ליה", "רבא"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 45).take 3 = ["רבי", "נחמיה", "למימר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 35).take 9 = ["ודבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "אין", "לצורך", "מקומו", "לא"]) ∧
    (movableFirstTanna false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 8).take 5 = ["נחמיה", "אומר", "אין", "ניטלין", "אלא"]) ∧
    (movableNehemiah true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MovingVesselsForThemselvesOrTheirPlace
