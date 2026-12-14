import VerifiedTalmud.Catalog
/-! 30b:3–4. The flags mark working on the Ninth of Av, mourning for Jerusalem, and Rabbi Akiva’s view. Rabbi Akiva holds that one who works never sees a sign of blessing, mourning or not. Rabban Shimon ben Gamliel in this baraita is taken as the second of that name. The Sages make the mourning decisive: whoever mourns for Jerusalem sees her joy, even if he worked. -/
namespace Talmud.WorkOnTheNinthOfAv
open Catalog

def paragraph3 : List String := ["תניא", "אידך", "רשב\"ג", "אומר", "כל", "האוכל", "ושותה", "בט'", "באב", "כאילו", "אוכל", "ושותה", "ביוה\"כ", "ר\"ע", "אומר", "כל", "העושה", "מלאכה", "בתשעה", "באב", "אינו", "רואה", "סימן", "ברכה", "לעולם"]
def paragraph4 : List String := ["וחכ\"א", "כל", "העושה", "מלאכה", "בט'", "באב", "ואינו", "מתאבל", "על", "ירושלים", "אינו", "רואה", "בשמחתה", "שנא'", "(ישעיהו", "סו,", "י)", "שמחו", "את", "ירושלם", "וגילו", "בה", "כל", "אוהביה", "שישו", "אתה", "משוש", "כל", "המתאבלים", "עליה", "מכאן", "אמרו", "כל", "המתאבל", "על", "ירושלים", "זוכה", "ורואה", "בשמחתה", "ושאינו", "מתאבל", "על", "ירושלים", "אינו", "רואה", "בשמחתה", "תניא", "נמי", "הכי", "כל", "האוכל", "בשר", "ושותה", "יין", "בט'", "באב", "עליו", "הכתוב", "אומר", "(יחזקאל", "לב,", "כז)", "ותהי", "עונותם", "על", "עצמותם:"]

def words : List String := paragraph3 ++ paragraph4
abbrev seesJoy (works mourns akivaView : Bool) : Bool := !works || (!akivaView && mourns)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 10 = ["כל", "העושה", "מלאכה", "בתשעה", "באב", "אינו", "רואה", "סימן", "ברכה", "לעולם"]) ∧
    (seesJoy true m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 57).take 7 = ["כל", "המתאבל", "על", "ירושלים", "זוכה", "ורואה", "בשמחתה"]) ∧
    (seesJoy w true false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WorkOnTheNinthOfAv
