import VerifiedTalmud.Catalog
/-! 20a:12–13. Abaye holds it is like expressing the oath with one’s own mouth, Rava that it is not; the function says whether an associated oath binds in each view. Shmuel limits the baraita to one who had already been vowing abstinence since that day; the flags mark that standing vow and the comparison to the day. -/
namespace Talmud.AssociatingWithAnOath
open Catalog

def paragraph12 : List String := ["ואזדו", "לטעמייהו", "דאיתמר", "מתפיס", "בשבועה", "אביי", "אמר", "כמוציא", "שבועה", "מפיו", "דמי", "ורבא", "אמר", "לאו", "כמוציא", "שבועה", "מפיו", "דמי"]
def paragraph13 : List String := ["מיתיבי", "איזה", "איסר", "האמור", "בתורה", "האומר", "הרי", "עלי", "שלא", "אוכל", "בשר", "ושלא", "אשתה", "יין", "כיום", "שמת", "בו", "אביו", "כיום", "שמת", "בו", "פלוני", "כיום", "שנהרג", "בו", "גדליה", "בן", "אחיקם", "כיום", "שראה", "ירושלים", "בחורבנה", "אסור", "ואמר", "שמואל", "והוא", "שנדור", "ובא", "מאותו", "היום"]

def words : List String := paragraph12 ++ paragraph13
abbrev bindsAsOath (sage : Person) (associated : Bool) : Bool := !associated || decide (sage = «abaye»)
abbrev bondForbids (vowedSinceThatDay likeThatDay : Bool) : Bool := vowedSinceThatDay && likeThatDay

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["ורבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 52).take 1 = ["שמואל"]) else
  if p = «gedaliah» then decide ((words.drop 43).take 3 = ["גדליה", "בן", "אחיקם"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «gedaliah» = true ∧
     (words.drop 5).take 6 = ["אביי", "אמר", "כמוציא", "שבועה", "מפיו", "דמי"]) ∧
    (bindsAsOath «abaye» true = true ∧ bindsAsOath «rava» true = false ∧ bindsAsOath «rava» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «gedaliah» = true ∧
     (words.drop 53).take 5 = ["והוא", "שנדור", "ובא", "מאותו", "היום"]) ∧
    (bondForbids v l = true ↔ v = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases l <;> decide

end Talmud.AssociatingWithAnOath
