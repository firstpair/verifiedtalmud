import VerifiedTalmud.Catalog
/-! 20b:3–4. The second flag marks the wording "the value of this ox". The baraita makes responsibility depend only on the words "upon me". -/
namespace Talmud.ThisOxOrItsValue
open Catalog

def paragraph3 : List String := ["גמ׳", "א\"ר", "חייא", "בר", "רב", "לא", "שנו", "אלא", "דאמר", "דמי", "שור", "זה", "עלי", "עולה", "אבל", "אמר", "שור", "זה", "עלי", "עולה", "כיון", "דאמר", "זה", "ומת", "אינו", "חייב", "באחריותו", "עלי", "להביאו", "קאמר"]
def paragraph4 : List String := ["מיתיבי", "שור", "זה", "עולה", "השור", "הקדש", "ומועלין", "בו", "מת", "או", "נגנב", "אינו", "חייב", "באחריותו", "שור", "זה", "עלי", "עולה", "השור", "הקדש", "ומועלין", "בו", "מת", "או", "נגנב", "חייב", "באחריותו"]

def words : List String := paragraph3 ++ paragraph4
abbrev responsible (uponMe saidValue : Bool) := uponMe && saidValue
abbrev baraita (uponMe : Bool) := uponMe

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 2).take 3 = ["חייא", "בר", "רב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 20).take 7 = ["כיון", "דאמר", "זה", "ומת", "אינו", "חייב", "באחריותו"]) ∧
    (responsible u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 44).take 13 = ["שור", "זה", "עלי", "עולה", "השור", "הקדש", "ומועלין", "בו", "מת", "או", "נגנב", "חייב", "באחריותו"]) ∧
    (baraita u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ThisOxOrItsValue
