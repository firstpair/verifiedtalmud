import VerifiedTalmud.Catalog
/-! 43b:8–12. Rabbi Yoḥanan’s classification of priests prompts a question about a third group. If the Mishnah states a rationale once for similar entries, omission is less informative. Contrast a policy of repeating it. The repeated rationale in the teeth case leads to the alternative baraita attributed to Rabbi Yehuda. It allows the group under the scriptural criterion while imposing a separate appearance restriction. Keep the two levels distinct. -/
namespace Talmud.AThirdClassAndAnAppearanceRule
open Catalog

def paragraph8 : List String := ["א\"ר", "יוחנן", "הקרחנין", "והננסין", "והזבלגנין", "פסולין", "לפי", "שאינן", "שוה", "בזרעו", "של", "אהרן", "קרחנין", "תנינא", "ננסין", "תנינא"]
def paragraph9 : List String := ["זבלגנין", "איצטריך", "ליה", "לאשמועינן", "ומהו", "דתימא", "משום", "מראית", "העין"]
def paragraph10 : List String := ["והא", "כל", "היכא", "דאיכא", "משום", "מראית", "העין", "איתנא", "קתני", "ושנשרו", "ריסי", "עיניו", "פסול", "מפני", "מראית", "העין", "מהו", "דתימא", "תני", "חדא", "וה\"ה", "לכולהו"]
def paragraph11 : List String := ["והא", "כל", "היכא", "דאיכא", "מיהדר", "ומיתנא", "קא", "הדר", "ותני", "ושניטלו", "שיניו", "פסול", "משום", "מראית", "העין", "אלא", "לאפוקי", "מהא", "דתניא", "דתניא", "הקרחנין", "והננסין", "והזבלגנין", "כשרים", "ולא", "אמרו", "פסול", "אלא", "משום", "מראית", "העין"]
def paragraph12 : List String := ["מאן", "האי", "תנא", "ר'", "יהודה", "היא", "דתניא", "ר'", "יהודה", "אומר", "(ויקרא", "א,", "ה)", "הכהנים", "לרבות", "הקרחנין:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context43bp8 : List String := ["א\"ר", "יוחנן", "הקרחנין", "והננסין", "והזבלגנין", "פסולין", "לפי", "שאינן", "שוה", "בזרעו", "של", "אהרן", "קרחנין", "תנינא", "ננסין", "תנינא"]
def context43bp12 : List String := ["מאן", "האי", "תנא", "ר'", "יהודה", "היא", "דתניא", "ר'", "יהודה", "אומר", "(ויקרא", "א,", "ה)", "הכהנים", "לרבות", "הקרחנין:"]
def notice (appearance restate earlier : Bool) := appearance && (restate || !earlier)
def eligible (baseRule appearance : Bool) := baseRule && !appearance
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context43bp8.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «aaron» then decide ((context43bp8.drop 11).take 1 = ["אהרן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context43bp12.drop 3).take 3 = ["ר'", "יהודה", "היא"]) else
  false

theorem textualCase (prior : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 2).take 4 = ["הקרחנין", "והננסין", "והזבלגנין", "פסולין"] ∧
     (words.drop 8).take 4 = ["שוה", "בזרעו", "של", "אהרן"] ∧
     (words.drop 12).take 4 = ["קרחנין", "תנינא", "ננסין", "תנינא"] ∧
     (words.drop 16).take 4 = ["זבלגנין", "איצטריך", "ליה", "לאשמועינן"] ∧
     (words.drop 38).take 3 = ["מפני", "מראית", "העין"] ∧
     (words.drop 43).take 4 = ["תני", "חדא", "וה\"ה", "לכולהו"]) ∧
    (notice true true prior ≠ notice true false prior ↔ prior = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

theorem consequence (appearance : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 56).take 6 = ["ושניטלו", "שיניו", "פסול", "משום", "מראית", "העין"] ∧
     (words.drop 62).take 4 = ["אלא", "לאפוקי", "מהא", "דתניא"] ∧
     (words.drop 70).take 8 = ["כשרים", "ולא", "אמרו", "פסול", "אלא", "משום", "מראית", "העין"] ∧
     (words.drop 81).take 3 = ["ר'", "יהודה", "היא"] ∧
     (words.drop 91).take 3 = ["הכהנים", "לרבות", "הקרחנין:"]) ∧
    (eligible true appearance = eligible false false ↔ appearance = true) := by
  refine ⟨by decide, ?_⟩
  cases appearance <;> decide

end Talmud.AThirdClassAndAnAppearanceRule
