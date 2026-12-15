import VerifiedTalmud.Catalog
/-! 29a:1–3. Compare possible reconsideration at each stage within this exchange. Do not treat the reply as a general procedural rule. Test only the proposed objection that a fugitive may be exceptional. Passing this test does not establish the broader conclusion. -/
namespace Talmud.AbayeAndTheFinalVerdict
open Catalog

def paragraph1 : List String := ["אבל", "בב\"ד", "של", "ישראל", "כיון", "דנפק", "ליה", "דינא", "לקטלא", "קטלי", "ליה"]
def paragraph2 : List String := ["א\"ל", "אביי", "ב\"ד", "של", "ישראל", "נמי", "אפשר", "דחזו", "ליה", "זכותא", "כי", "חזו", "ליה", "זכותא", "מקמי", "דליגמר", "דינא", "בתר", "גמר", "דינא", "תו", "לא", "חזו", "ליה", "זכותא"]
def paragraph3 : List String := ["לימא", "מסייעא", "ליה", "כ\"מ", "שיעמדו", "שנים", "ויאמרו", "מעידים", "אנו", "את", "איש", "פלוני", "שנגמר", "דינו", "בבית", "דינו", "של", "פלוני", "ופלוני", "ופלוני", "עדיו", "ה\"ז", "יהרג", "דלמא", "בורח", "שאני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reconsider (abaye finalVerdict : Bool) := abaye || !finalVerdict
abbrev support (fugitive exceptional : Bool) := !(fugitive && exceptional)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 10 = ["א\"ל", "אביי", "ב\"ד", "של", "ישראל", "נמי", "אפשר", "דחזו", "ליה", "זכותא"] ∧
     (words.drop 28).take 8 = ["בתר", "גמר", "דינא", "תו", "לא", "חזו", "ליה", "זכותא"]) ∧
    (reconsider true f ≠ reconsider false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 48).take 6 = ["שנגמר", "דינו", "בבית", "דינו", "של", "פלוני"] ∧
     (words.drop 59).take 3 = ["דלמא", "בורח", "שאני"]) ∧
    (support true e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AbayeAndTheFinalVerdict
