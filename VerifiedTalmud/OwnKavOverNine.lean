import VerifiedTalmud.Catalog
/-! 38a:3–5. A person prefers his own single kav though it is the smaller amount. Rav Kahana, who gives this reason, has several namesakes and is not linked. The flag marks the concern that the owner made the produce teruma or tithe for other produce. -/
namespace Talmud.OwnKavOverNine
open Catalog

def paragraph3 : List String := ["גמ׳", "מאי", "טעמא", "אמר", "רב", "כהנא", "אדם", "רוצה", "בקב", "שלו", "מתשעה", "קבים", "של", "חבירו", "ורב", "נחמן", "בר", "יצחק", "אמר", "חיישינן", "שמא", "עשאן", "המפקיד", "תרומה", "ומעשר", "על", "מקום", "אחר"]
def paragraph4 : List String := ["מיתיבי", "המפקיד", "פירות", "אצל", "חבירו", "הרי", "זה", "לא", "יגע", "בהן", "לפיכך", "בעל", "הבית", "עושה", "אותן", "תרומה", "ומעשר", "על", "מקום", "אחר", "בשלמא", "לרב", "כהנא", "היינו", "דקתני", "לפיכך"]
def paragraph5 : List String := ["אלא", "לרב", "נחמן", "בר", "יצחק", "מאי", "לפיכך", "הכי", "קאמר", "השתא", "דאמור", "רבנן", "לא", "נזבין", "דחיישינן", "לפיכך", "בעל", "הבית", "עושה", "אותן", "תרומה", "ומעשר", "על", "מקום", "אחר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev maySell (mayBeDesignatedTithe : Bool) := !mayBeDesignatedTithe

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 4 = ["ורב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (own others : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 6).take 8 = ["אדם", "רוצה", "בקב", "שלו", "מתשעה", "קבים", "של", "חבירו"]) ∧
    (own = 1 → others = 9 → own < others) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 66).take 3 = ["לא", "נזבין", "דחיישינן"]) ∧
    (maySell d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OwnKavOverNine
