import VerifiedTalmud.Catalog
/-! 52a:11–12. He writes on paper or a shard “you are betrothed to me”, even if it is not worth a peruta; Abaye explains the clause as the levirate marriage contract. Flags: written; worth a peruta. From the first husband’s property; if he left none, the Sages enacted it from the second, so that she not be easy for him to divorce. Flags: the first husband has assets; the enactment. -/
namespace Talmud.LeviratesMarriageDocument
open Catalog

def paragraph11 : List String := ["ת\"ר", "כיצד", "מאמר", "נתן", "לה", "כסף", "או", "שוה", "כסף", "ובשטר", "כיצד", "בשטר", "כיצד", "כדאמרן", "כתב", "לה", "על", "הנייר", "או", "על", "החרס", "אע\"פ", "שאין", "בו", "שוה", "פרוטה", "הרי", "את", "מקודשת", "לי", "אמר", "אביי", "ה\"ק", "שטר", "כתובת", "יבמין", "כיצד"]
def paragraph12 : List String := ["כתב", "לה", "אנא", "פלוני", "בר", "פלוני", "קבילית", "ית", "פלונית", "יבמתי", "עלי", "לזון", "ולפרנסה", "כראוי", "ובלבד", "שתהא", "כתובתה", "על", "נכסי", "בעלה", "הראשון", "ואי", "לית", "לה", "מראשון", "תקינו", "לה", "רבנן", "משני", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev betrothsByDocument (written worthPeruta : Bool) : Bool := written
abbrev ketubahFromSecond (firstHasAssets enacted : Bool) : Bool := !firstHasAssets && enacted

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 30).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 7 = ["כתב", "לה", "על", "הנייר", "או", "על", "החרס"]) ∧
    (betrothsByDocument true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 58).take 8 = ["ואי", "לית", "לה", "מראשון", "תקינו", "לה", "רבנן", "משני"]) ∧
    (ketubahFromSecond false true = true ∧ ketubahFromSecond true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviratesMarriageDocument
