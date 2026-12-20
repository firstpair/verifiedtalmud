import VerifiedTalmud.Catalog
/-! 44b:12. Rabbi Yoḥanan and Reish Lakish transmit alternative scopes. Hold gold as the destination for second-tithe value. Both readings give Beit Hillel permission. They differ for Beit Shammai only when starting from produce. A narrower version of Beit Hillel could accept exchange from produce yet classify gold as produce relative to silver. The expressly stated silver case rules out exactly that account. -/
namespace Talmud.TheStrongCaseOfSilverForGold
open Catalog

def words : List String := ["ולמ\"ד", "אף", "בפירות", "על", "דינרין", "מחלוקת", "אדמיפלגי", "בסלעין", "על", "דינרין", "לפלוג", "בפירות", "על", "דינרין", "אי", "איפלוג", "בפירות", "על", "דינרין", "הוה", "אמינא", "ה\"מ", "בפירות", "על", "דינרין", "אבל", "בסלעין", "על", "דינרין", "מודו", "להן", "בית", "הלל", "לבית", "שמאי", "דדהבא", "לגבי", "כספא", "פירא", "הוי", "ולא", "מחללינן", "קמ\"ל"]
def context44bp10 : List String := ["תנן", "התם", "בית", "שמאי", "אומרים", "לא", "יעשה", "אדם", "סלעין", "דינרי", "זהב", "ובית", "הלל", "מתירין", "ר'", "יוחנן", "וריש", "לקיש", "חד", "אמר", "מחלוקת", "בסלעים", "על", "דינרין", "דב\"ש", "סברי", "כספא", "טבעא", "ודהבא", "פירא", "וטבעא", "אפירא", "לא", "מחללינן", "וב\"ה", "סברי", "כספא", "פירא", "ודהבא", "טבעא", "ופירא", "אטבעא", "מחללינן", "אבל", "פירות", "על", "דינרין", "דברי", "הכל", "מחללינן"]
def context44bp11 : List String := ["מ\"ט", "מידי", "דהוה", "אכסף", "לב\"ה", "כסף", "לב\"ה", "אע\"ג", "דכספא", "לגבי", "דהבא", "פירא", "הוי", "לגבי", "פירא", "טבעא", "הוי", "זהב", "נמי", "לב\"ש", "אע\"ג", "דדהבא", "לגבי", "כספא", "פירא", "הוי", "לגבי", "פירא", "טבעא", "הוי", "וחד", "אמר", "אף", "בפירות", "על", "דינרין", "מחלוקת"]


def permit (hillel broad silver : Bool) := hillel || (!silver && !broad)
def narrowerHillel (silver : Bool) := !silver

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context44bp10.drop 14).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context44bp10.drop 16).take 2 = ["וריש", "לקיש"]) else
  false

theorem bothReports (silver wide : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context44bp10.drop 2).take 12 = ["בית", "שמאי", "אומרים", "לא", "יעשה", "אדם", "סלעין", "דינרי", "זהב", "ובית", "הלל", "מתירין"] ∧
     (context44bp11.drop 30).take 7 = ["וחד", "אמר", "אף", "בפירות", "על", "דינרין", "מחלוקת"] ∧
     (words.drop 0).take 6 = ["ולמ\"ד", "אף", "בפירות", "על", "דינרין", "מחלוקת"]) ∧
    ((permit false true silver ≠ permit false false silver ↔ silver = false) ∧ permit true wide silver = true) := by
  refine ⟨by decide, ?_⟩
  cases silver <;> cases wide <;> decide

theorem stronger (silver : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context44bp10.drop 2).take 12 = ["בית", "שמאי", "אומרים", "לא", "יעשה", "אדם", "סלעין", "דינרי", "זהב", "ובית", "הלל", "מתירין"] ∧
     (words.drop 14).take 5 = ["אי", "איפלוג", "בפירות", "על", "דינרין"] ∧
     (words.drop 25).take 10 = ["אבל", "בסלעין", "על", "דינרין", "מודו", "להן", "בית", "הלל", "לבית", "שמאי"] ∧
     (words.drop 40).take 3 = ["ולא", "מחללינן", "קמ\"ל"]) ∧
    (permit true true silver ≠ narrowerHillel silver ↔ silver = true) := by
  refine ⟨by decide, ?_⟩
  cases silver <;> decide

end Talmud.TheStrongCaseOfSilverForGold
