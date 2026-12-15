import VerifiedTalmud.Catalog
/-! 15b:5–8. The first flag marks Rav Ḥisda’s view, the second that the second signature has been fully ratified. Read as Rava or Rav Ashi read it, the mishna validates such a bill of divorce, which excludes Rav Ḥisda, who invalidates it even then. The flags are as before. Rav Ḥisda answers that the mishna uses the style “not only this but also that”, so nothing can be inferred from it; on his view the bill stays invalid whether or not the second signature was ratified. -/
namespace Talmud.NotOnlyThisButAlsoThatForTheSecondSignature
open Catalog

def paragraph5 : List String := ["אלא", "או", "כדרבא", "או", "כדרב", "אשי"]
def paragraph6 : List String := ["ולאפוקי", "מדרב", "חסדא"]
def paragraph7 : List String := ["אמר", "לך", "רב", "חסדא", "ולטעמיך", "בפני", "נכתב", "אבל", "לא", "בפני", "נחתם", "ל\"ל", "אלא", "לא", "זו", "אף", "זו", "קתני"]
def paragraph8 : List String := ["הכא", "נמי", "לא", "זו", "אף", "זו", "קתני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev valid (hisda ratifiedSecond : Bool) : Bool := !hisda && ratifiedSecond

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["כדרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["כדרב", "אשי"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["מדרב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 6).take 3 = ["ולאפוקי", "מדרב", "חסדא"]) ∧
    (valid false true = true ∧ valid true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 7 = ["הכא", "נמי", "לא", "זו", "אף", "זו", "קתני"]) ∧
    (valid true r = valid true (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NotOnlyThisButAlsoThatForTheSecondSignature
