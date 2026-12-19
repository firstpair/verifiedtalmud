import VerifiedTalmud.Catalog
/-! 22b:16–19. Read the general rule in light of Rabbi Akiva’s derivation. The Rabbis allow a restriction to definite cases, leaving room for the lower value suggested by the sin offering. The joined clause closes precisely that gap. In the alternative derivation record two possible textual links to the misuse offering. For the last case the valuation word is absent and the repeated word for ram supplies the link. -/
namespace Talmud.ValuationOfTheDoubtfulOffering
open Catalog

def paragraph16 : List String := ["ואי", "מזאת", "תורת", "האשם", "הוה", "אמינא", "כי", "אמינא", "תורה", "אחת", "לכל", "אשמות", "הני", "מילי", "בשאר", "אשמות", "ודאין"]
def paragraph17 : List String := ["אבל", "אשם", "תלוי", "כיון", "דעל", "ספק", "חלב", "קאתי", "אימא", "לא", "יהא", "ספיקו", "חמור", "מודאו", "מה", "ודאו", "חטאת", "בת", "דנקא", "אף", "ספיקו", "אשם", "בר", "דנקא", "אהכי", "כתב", "רחמנא", "ואם", "נפש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון"]
def paragraph18 : List String := ["הא", "ניחא", "למאן", "דדריש", "זאת", "תורת", "האשם", "אלא", "למאן", "דלא", "דריש", "זאת", "תורת", "האשם", "מאי", "איכא", "למימר", "יליף", "בערכך", "בערכך", "מאשם", "מעילה"]
def paragraph19 : List String := ["אשם", "שפחה", "חרופה", "לא", "כתב", "בה", "בערכך", "ילפינן", "באיל", "איל:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context22bp14 : List String := ["ור\"ע", "אשם", "בכסף", "שקלים", "נפקא", "ליה", "(ויקרא", "ז,", "א)", "מזאת", "תורת", "האשם", "תורה", "אחת", "לכל", "האשמות", "לאשם", "דבכסף", "שקלים"]
def context22bp15 : List String := ["ורבנן", "אע\"ג", "דכתיב", "זאת", "תורת", "האשם", "איצטריך", "למכתב", "ואם", "נפש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "תחתון", "מעליון"]
def reaches (definite universal linkedClause : Bool) := definite || universal || linkedClause
def comparison (valued hasRam : Bool) := valued || hasRam
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context22bp14.drop 0).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (d u : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["תורה", "אחת", "לכל", "אשמות"] ∧
     (words.drop 17).take 3 = ["אבל", "אשם", "תלוי"] ∧
     (words.drop 36).take 5 = ["אף", "ספיקו", "אשם", "בר", "דנקא"] ∧
     (words.drop 46).take 5 = ["וי\"ו", "מוסיף", "על", "ענין", "ראשון"]) ∧
    (((context22bp14.drop 1).take 3 = ["אשם", "בכסף", "שקלים"] ∧ (context22bp15.drop 0).take 1 = ["ורבנן"]) ∧ (reaches d u false ≠ reaches d u true ↔ d = false ∧ u = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases u <;> decide

theorem consequence (r : Bool) :
    ((words.drop 68).take 5 = ["יליף", "בערכך", "בערכך", "מאשם", "מעילה"] ∧
     (words.drop 76).take 4 = ["לא", "כתב", "בה", "בערכך"] ∧
     (words.drop 80).take 3 = ["ילפינן", "באיל", "איל:"]) ∧
    (comparison false r = r ∧ comparison true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ValuationOfTheDoubtfulOffering
