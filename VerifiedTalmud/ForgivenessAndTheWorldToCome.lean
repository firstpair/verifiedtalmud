import VerifiedTalmud.Catalog
/-! 9a:16–17. A heavenly voice told them all that they were destined for the World to Come; the second flag marks that. Their sin of not fasting on Yom Kippur was forgiven; the first flag marks that forgiveness. What David’s part was is asked next and not modeled. -/
namespace Talmud.ForgivenessAndTheWorldToCome
open Catalog

def paragraph16 : List String := ["לאהליהם", "שהלכו", "ומצאו", "נשיהם", "בטהרה", "שמחים", "שנהנו", "מזיו", "השכינה", "וטובי", "לב", "שכל", "אחד", "ואחד", "נתעברה", "אשתו", "בבן", "זכר", "על", "כל", "הטובה", "שיצתה", "בת", "קול", "ואמרה", "להם", "כולכם", "מזומנין", "לחיי", "העולם", "הבא"]
def paragraph17 : List String := ["לדוד", "עבדו", "ולישראל", "עמו", "בשלמא", "לישראל", "עמו", "דאחיל", "להו", "עון", "יום", "הכפורים", "אלא", "לדוד", "עבדו", "מאי", "היא"]

def words : List String := paragraph16 ++ paragraph17
abbrev glad (forgivenFast worldToCome : Bool) := forgivenFast || worldToCome

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 31).take 2 = ["לדוד", "עבדו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 26).take 5 = ["כולכם", "מזומנין", "לחיי", "העולם", "הבא"]) ∧
    (glad f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 38).take 5 = ["דאחיל", "להו", "עון", "יום", "הכפורים"]) ∧
    (glad true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ForgivenessAndTheWorldToCome
