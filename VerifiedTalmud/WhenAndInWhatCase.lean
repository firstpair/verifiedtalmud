import VerifiedTalmud.Catalog
/-! 82a:2–5. The flag marks the term “in what case”; without it the term is “when”. For Rabbi Yehoshua ben Levi both terms explain; for Rabbi Yoḥanan “when” explains and “in what case” disputes. The first flag selects Rabbi Yehuda’s statement, the second a man with another trade. Rabbi Yehuda qualifies him as a witness; the Rabbis of the baraita disqualify him either way, so the statement opening with “when” disputes them. -/
namespace Talmud.WhenAndInWhatCase
open Catalog

def paragraph2 : List String := ["גופא", "א\"ר", "יהושע", "בן", "לוי", "כל", "מקום", "שאמר", "ר'", "יהודה", "אימתי", "ובמה", "במשנתינו", "אינו", "אלא", "לפרש", "דברי", "חכמים", "ור'", "יוחנן", "אמר", "אימתי", "לפרש", "ובמה", "לחלוק"]
def paragraph3 : List String := ["ואימתי", "לפרש", "הוא", "והא", "תנן", "ואלו", "הן", "הפסולים", "המשחק", "בקוביא", "ומלוה", "בריבית", "ומפריחי", "יונים", "וסוחרי", "שביעית"]
def paragraph4 : List String := ["אמר", "ר'", "יהודה", "אימתי", "בזמן", "שאין", "לו", "אומנות", "אלא", "היא", "אבל", "יש", "לו", "אומנות", "שלא", "היא", "הרי", "זה", "כשר"]
def paragraph5 : List String := ["ותני", "עלה", "בברייתא", "וחכ\"א", "בין", "שאין", "לו", "אומנות", "אלא", "היא", "ובין", "שיש", "לו", "אומנות", "שלא", "היא", "הרי", "זה", "פסול"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev explains (p : Person) (inWhatCase : Bool) : Option Bool := if p = «rabbi-yehoshua-b-levi» then some true else if p = «rabbi-yochanan-b-napacha» then some (!inWhatCase) else none
abbrev qualified (yehudaView otherTrade : Bool) := yehudaView && otherTrade

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 5 = ["יהושע", "בן", "לוי", "כל", "מקום"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["יהודה", "אימתי", "ובמה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 4 = ["יוחנן", "אמר", "אימתי", "לפרש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["אינו", "אלא", "לפרש", "דברי", "חכמים"] ∧
     (words.drop 21).take 4 = ["אימתי", "לפרש", "ובמה", "לחלוק"]) ∧
    (explains «rabbi-yehoshua-b-levi» false = some true ∧ explains «rabbi-yehoshua-b-levi» true = some true ∧ explains «rabbi-yochanan-b-napacha» false = some true ∧ explains «rabbi-yochanan-b-napacha» true = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 6 = ["בזמן", "שאין", "לו", "אומנות", "אלא", "היא"] ∧
     (words.drop 70).take 9 = ["ובין", "שיש", "לו", "אומנות", "שלא", "היא", "הרי", "זה", "פסול"]) ∧
    (qualified true true = true ∧ qualified true false = false ∧ qualified false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhenAndInWhatCase
