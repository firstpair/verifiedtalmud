import VerifiedTalmud.Catalog
/-! 25b:13–14. The verse in Ezekiel speaks of a lean animal; for the fat sheep of the daily offering they are not. The first flag is a lean animal; the second the thigh or shoulder. Both follow the quality of the meat: the mishna’s tanna by the size of the limb, Rabbi Yosei HaGelili by its fat. The ר׳ יוסי here is Rabbi Yosei HaGelili, as the context of the baraita shows. The first flag is the mishna’s tanna; the second Rabbi Yosei. -/
namespace Talmud.LimbOrFatOfTheMeat
open Catalog

def paragraph13 : List String := ["והכתיב", "(יחזקאל", "כד,", "ד)", "כל", "נתח", "טוב", "ירך", "וכתף", "ההיא", "בכחושה"]
def paragraph14 : List String := ["אמר", "רבא", "בין", "תנא", "דידן", "ובין", "ר'", "יוסי", "בתר", "עילויא", "דבשרא", "אזלינן", "מר", "אזיל", "בתר", "איברא", "דבישרא", "ומר", "אזיל", "בתר", "שמנא", "דבישרא"]

def words : List String := paragraph13 ++ paragraph14
abbrev bestCut (lean thighOrShoulder : Bool) : Bool := lean && thighOrShoulder
abbrev criterionLimb (tannaOfMishna : Bool) (yosei : Bool) : Bool := tannaOfMishna && !yosei

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 17).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 9).take 2 = ["ההיא", "בכחושה"]) ∧
    (bestCut true true = true ∧ bestCut false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 23).take 10 = ["מר", "אזיל", "בתר", "איברא", "דבישרא", "ומר", "אזיל", "בתר", "שמנא", "דבישרא"]) ∧
    (criterionLimb true false = true ∧ criterionLimb t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LimbOrFatOfTheMeat
