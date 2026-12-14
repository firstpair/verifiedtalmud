import VerifiedTalmud.Catalog
/-! 28a:11–12. The flags mark that the man wore the uniform before and that Rabbi Yehoshua was appeased. Then the former Nasi, Rabban Gamliel (ר״ג, his servants named in the passage), keeps it. The flags mark one who sprinkles and the son of one who sprinkles. One who is neither may not challenge the sprinkler son of a sprinkler. -/
namespace Talmud.SprinklerSonOfASprinkler
open Catalog

def paragraph11 : List String := ["אמרו", "מאן", "ניזיל", "ולימא", "להו", "לרבנן", "אמר", "להו", "ההוא", "כובס", "אנא", "אזילנא", "שלח", "להו", "ר'", "יהושע", "לבי", "מדרשא", "מאן", "דלביש", "מדא", "ילבש", "מדא", "ומאן", "דלא", "לביש", "מדא", "יימר", "ליה", "למאן", "דלביש", "מדא", "שלח", "מדך", "ואנא", "אלבשיה", "אמר", "להו", "ר\"ע", "לרבנן", "טרוקו", "גלי", "דלא", "ליתו", "עבדי", "דר\"ג", "ולצערו", "לרבנן"]
def paragraph12 : List String := ["א\"ר", "יהושע", "מוטב", "דאיקום", "ואיזיל", "אנא", "לגבייהו", "אתא", "טרף", "אבבא", "א\"ל", "מזה", "בן", "מזה", "יזה", "ושאינו", "לא", "מזה", "ולא", "בן", "מזה", "יאמר", "למזה", "בן", "מזה", "מימיך", "מי", "מערה", "ואפרך", "אפר", "מקלה", "א\"ל", "ר\"ע", "רבי", "יהושע", "נתפייסת", "כלום", "עשינו", "אלא", "בשביל", "כבודך", "למחר", "אני", "ואתה", "נשכים", "לפתחו"]

def words : List String := paragraph11 ++ paragraph12
abbrev staysNasi (incumbent appeased : Bool) : Bool := incumbent && appeased
abbrev mayChallenge (sprinkler sonOfSprinkler : Bool) : Bool := sprinkler || sonOfSprinkler

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 4 = ["שלח", "להו", "ר'", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 36).take 4 = ["אמר", "להו", "ר\"ע", "לרבנן"]) else
  if p = «rabban-gamliel» then decide ((words.drop 44).take 2 = ["עבדי", "דר\"ג"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 5 = ["מאן", "דלביש", "מדא", "ילבש", "מדא"]) ∧
    (staysNasi true true = true ∧ staysNasi false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 59).take 4 = ["מזה", "בן", "מזה", "יזה"]) ∧
    (mayChallenge false false = false ∧ mayChallenge true s = true ∧ mayChallenge p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.SprinklerSonOfASprinkler
