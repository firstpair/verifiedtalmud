import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139a:12–13. Only Joseph is said to abstain, from the day he parted from his brothers; Rabbi Malai, who cites it, has no catalog entry and is not modeled. He adds the eleven brothers who drank with Joseph in Egypt (“and they drank and became drunk with him”). -/
namespace Talmud.JosephTastedNoWine
open Catalog

def paragraph12 : List String := ["ואמר", "רבי", "מלאי", "משום", "ר'", "יצחק", "מגדלאה", "מיום", "שפירש", "יוסף", "מאחיו", "לא", "טעם", "טעם", "יין", "דכתיב", "(בראשית", "מט,", "כו)", "ולקדקד", "נזיר", "אחיו"]
def paragraph13 : List String := ["ר'", "יוסי", "בר'", "חנינא", "אמר", "אף", "הן", "לא", "טעמו", "טעם", "יין", "דכתיב", "(בראשית", "מג,", "לד)", "וישתו", "וישכרו", "עמו", "מכלל", "דעד", "האידנא", "לא", "(הוה", "שיכרות)", "ואידך", "שיכרות", "הוא", "דלא", "הוה", "שתיה", "מיהא", "הוה"]

def words : List String := paragraph12 ++ paragraph13
abbrev brothersPresent : Nat := 11
abbrev abstainers (brothersToo : Bool) : Nat := if brothersToo then 1 + brothersPresent else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-migdal» then decide ((words.drop 4).take 3 = ["ר'", "יצחק", "מגדלאה"]) else
  if p = «joseph» then decide ((words.drop 8).take 2 = ["שפירש", "יוסף"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 22).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak-of-migdal» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 8 = ["מיום", "שפירש", "יוסף", "מאחיו", "לא", "טעם", "טעם", "יין"]) ∧
    (abstainers false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-of-migdal» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 27).take 6 = ["אף", "הן", "לא", "טעמו", "טעם", "יין"]) ∧
    (abstainers true = 12 ∧ abstainers true = abstainers false + brothersPresent) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JosephTastedNoWine
