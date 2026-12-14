import VerifiedTalmud.Catalog
/-! 21b:4. The first flag marks that the verse uses the word for passing over, the second that the one so described went ahead. Aḥimaatz overtook the Cushite, so passing means going first. Rav Naḥman bar Yitzḥak and Abaye give one verse each, and an unattributed third follows. -/
namespace Talmud.OverMeansPrecedence
open Catalog

def words : List String := ["מאי", "משמע", "דהאי", "עובר", "לישנא", "דאקדומי", "הוא", "אמר", "רב", "נחמן", "בר", "יצחק", "אמר", "קרא", "(שמואל", "ב", "יח,", "כג)", "וירץ", "אחימעץ", "דרך", "הככר", "ויעבר", "את", "הכושי", "אביי", "אמר", "מהכא", "(בראשית", "לג,", "ג)", "והוא", "עבר", "לפניהם", "ואיבעית", "אימא", "מהכא", "(מיכה", "ב,", "יג)", "ויעבר", "מלכם", "לפניהם", "וה'", "בראשם"]

abbrev precedence (verseUsesOver goesFirst : Bool) : Bool := verseUsesOver && goesFirst
abbrev sources (named anonymous : Nat) : Nat := named + anonymous

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 7).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «abaye» then decide ((words.drop 25).take 3 = ["אביי", "אמר", "מהכא"]) else
  if p = «ahimaaz» then decide ((words.drop 18).take 2 = ["וירץ", "אחימעץ"]) else
  false

theorem textualCase (v g : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ahimaaz» = true ∧
     (words.drop 22).take 3 = ["ויעבר", "את", "הכושי"]) ∧
    (precedence true g = g ∧ (precedence v g = true → v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases g <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ahimaaz» = true ∧
     (words.drop 34).take 3 = ["ואיבעית", "אימא", "מהכא"]) ∧
    (n = 2 → sources n 1 = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sources
  omega

end Talmud.OverMeansPrecedence
