import VerifiedTalmud.Catalog
/-! 30b:1–2. The flags mark Beit Shammai’s view and a levirate betrothal. Only on their view does betrothal acquire fully. The flags mark that the levir married her before divorcing and that he divorced. A divorce without marriage leaves the rival permitted; marriage first excludes it. -/
namespace Talmud.RivalAfterLevirateBetrothal
open Catalog

def paragraph1 : List String := ["קנין", "גמור", "קמ\"ל", "דלא", "כב\"ש"]
def paragraph2 : List String := ["ולרב", "נחמן", "קשיא", "דרב", "אשי", "וכ\"ת", "הוא", "הדין", "דאפי'", "מת", "ואחר", "כך", "גירש", "צרתה", "מותרת", "אלא", "זו", "היא", "למעוטי", "מאי", "למעוטי", "כנס", "ואח\"כ", "גירש"]

def words : List String := paragraph1 ++ paragraph2
abbrev fullAcquisition (shammaiView betrothal : Bool) : Bool := shammaiView && betrothal
abbrev rivalPermitted (marriedFirst divorced : Bool) : Bool := divorced && !marriedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 3 = ["ולרב", "נחמן", "קשיא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 3 = ["קשיא", "דרב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["קנין", "גמור"]) ∧
    (fullAcquisition true true = true ∧ fullAcquisition false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 4 = ["למעוטי", "מאי", "למעוטי", "כנס"]) ∧
    (rivalPermitted false true = true ∧ rivalPermitted true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RivalAfterLevirateBetrothal
