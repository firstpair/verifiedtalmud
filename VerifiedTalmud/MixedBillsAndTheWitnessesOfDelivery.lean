import VerifiedTalmud.Catalog
/-! 86b:32–33. The first flag marks the view of Rabbi Elazar of the mishna, for whom the witnesses of delivery effect the divorce, the second that the bill must also be given for her sake. Read so, the agent cannot know which bill divorces whom. Rabbi Elazar, the Tanna of the mishna, is not given a catalog entry here. Abaye says Rabbi Elazar requires writing for her sake but not giving for her sake, so handing both bills to each wife works even on his view. -/
namespace Talmud.MixedBillsAndTheWitnessesOfDelivery
open Catalog

def paragraph32 : List String := ["גמ׳", "מאן", "תנא", "אמר", "ר'", "ירמיה", "דלא", "כר'", "אלעזר", "דאי", "ר'", "אלעזר", "כיון", "דאמר", "עדי", "מסירה", "כרתי", "הא", "לא", "ידעי", "בהי", "מינייהו", "קא", "מגרשה"]
def paragraph33 : List String := ["אביי", "אמר", "אפי'", "תימא", "ר'", "אלעזר", "אימא", "דבעי", "ר'", "אלעזר", "כתיבה", "לשמה", "נתינה", "לשמה", "מי", "בעי:"]

def words : List String := paragraph32 ++ paragraph33
abbrev mixedValid (elazarView needsGivingForHer : Bool) := !elazarView || !needsGivingForHer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 4).take 2 = ["ר'", "ירמיה"]) else
  if p = «abaye» then decide ((words.drop 24).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 3 = ["עדי", "מסירה", "כרתי"]) ∧
    (mixedValid true true = false ∧ mixedValid false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 5 = ["כתיבה", "לשמה", "נתינה", "לשמה", "מי"]) ∧
    (mixedValid true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedBillsAndTheWitnessesOfDelivery
