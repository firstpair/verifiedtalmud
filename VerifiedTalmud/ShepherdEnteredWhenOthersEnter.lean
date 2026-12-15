import VerifiedTalmud.Catalog
/-! 93b:1–2. The first flag marks guarding the way people guard, the second a loss beyond his control. On the view Abaye questions, entering when others enter is enough to exempt him. The baraita counts a raid like that of Sheba (Job 1:15) among the losses beyond his control for which a paid bailee is exempt; the reply places it with the town’s guards. -/
namespace Talmud.ShepherdEnteredWhenOthersEnter
open Catalog

def paragraph1 : List String := ["הא", "נטר", "כדנטרי", "אינשי", "אמר", "ליה", "אביי", "אלא", "מעתה", "על", "למתא", "בעידנא", "דעיילי", "אינשי", "הכי", "נמי", "דפטור", "אמר", "ליה", "אין", "גנא", "פורתא", "בעידנא", "דגנו", "אינשי", "הכי", "נמי", "דפטור", "א\"ל", "אין"]
def paragraph2 : List String := ["איתיביה", "אלו", "הם", "אונסין", "ששומר", "שכר", "פטור", "עליהן", "כגון", "(איוב", "א,", "טו)", "ותפל", "שבא", "ותקחם", "ואת", "הנערים", "הכו", "לפי", "חרב", "אמר", "ליה", "התם", "בחזני", "מתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt (likeOthers forceMajeure : Bool) : Bool := likeOthers || forceMajeure

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 8 = ["על", "למתא", "בעידנא", "דעיילי", "אינשי", "הכי", "נמי", "דפטור"]) ∧
    (exempt true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 42).take 3 = ["ותפל", "שבא", "ותקחם"]) ∧
    (exempt l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShepherdEnteredWhenOthersEnter
