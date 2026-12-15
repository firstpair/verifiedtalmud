import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:16–19. In Abaye the Elder’s two-brother sequence true denotes the elder. Return to him after both refusals. Keep eligibility fixed and distinguish precedence from the inheritance consequence of performing the act. -/
namespace Talmud.EldestPriorityAndYoungerSuccess
open Catalog

def paragraph16 : List String := ["ואימא", "כי", "ליכא", "בכור", "קדם", "קטן", "זכה", "ואי", "איכא", "בכור", "קדם", "קטן", "לא", "זכה", "אמר", "קרא", "(דברים", "כה,", "ה)", "כי", "ישבו", "אחים", "יחדו", "הוקשה", "ישיבת", "אחים", "זה", "לזה"]
def paragraph17 : List String := ["ואימא", "כי", "איכא", "בכור", "ליהדר", "אגדול", "כי", "ליכא", "בכור", "אין", "חוזרין", "אצל", "גדול", "אלמה", "תני", "אביי", "קשישא", "מצוה", "בגדול", "לייבם", "לא", "רצה", "הולכים", "אצל", "אחיו", "הקטן", "לא", "רצה", "חוזרין", "אצל", "גדול"]
def paragraph18 : List String := ["כבכור", "מה", "בכור", "בכורתו", "גרמה", "לו", "אף", "גדול", "גדולתו", "גרמה", "לו"]
def paragraph19 : List String := ["ואימא", "כי", "מייבם", "בכור", "לישקול", "נחלה", "כי", "מייבם", "פשוט", "לא", "לישקול", "נחלה", "אמר", "קרא", "יקום", "על", "שם", "אחיו", "והרי", "קם"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev firstChoice (eldest _firstborn : Bool) := eldest
abbrev succeeds (eligible acts : Bool) := eligible && acts
abbrev approach (declines youngerDeclines : Bool) := if declines then [true,false] ++ (if youngerDeclines then [true] else []) else [true]

def inPassage (p : Person) : Bool :=
  if p = «abaye-the-elder» then decide ((words.drop 43).take 2 = ["אביי", "קשישא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye-the-elder» = true ∧
     (words.drop 19).take 9 = ["כי", "ישבו", "אחים", "יחדו", "הוקשה", "ישיבת", "אחים", "זה", "לזה"] ∧
     (words.drop 42).take 6 = ["תני", "אביי", "קשישא", "מצוה", "בגדול", "לייבם"] ∧
     (words.drop 54).take 5 = ["לא", "רצה", "חוזרין", "אצל", "גדול"]) ∧
    ((approach true d).getLast? = some true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye-the-elder» = true ∧
     (words.drop 65).take 5 = ["אף", "גדול", "גדולתו", "גרמה", "לו"] ∧
     (words.drop 82).take 8 = ["אמר", "קרא", "יקום", "על", "שם", "אחיו", "והרי", "קם"]) ∧
    (firstChoice false f = false ∧ firstChoice true f = true ∧ succeeds true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EldestPriorityAndYoungerSuccess
