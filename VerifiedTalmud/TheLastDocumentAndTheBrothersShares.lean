import VerifiedTalmud.Catalog
/-! 25a:3–5. Restrict the comparison to the listed documents. Leave the numbered identity of Rav Asi open. Hold Rabbi Yoḥanan’s document ruling fixed. Compare the stated classification as purchasers with the possible inheritance-only reading left open by the document argument. -/
namespace Talmud.TheLastDocumentAndTheBrothersShares
open Catalog

def paragraph3 : List String := ["וכן", "אמר", "רב", "אסי", "כולן", "אין", "פוסלין", "חוץ", "מן", "האחרון", "ור'", "יוחנן", "אמר", "אף", "אחרון", "נמי", "אינו", "פוסל"]
def paragraph4 : List String := ["ואזדא", "רבי", "יוחנן", "לטעמיה", "דא\"ר", "אסי", "א\"ר", "יוחנן", "האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]
def paragraph5 : List String := ["וצריכא", "דאי", "איתמר", "בהא", "בהא", "קאמר", "רבי", "יוחנן", "דאין", "ברירה", "משום", "דבעינן", "לה", "לשמה", "אבל", "התם", "מכר", "הוא", "דאמר", "רחמנא", "ליהדר", "ביובל", "אבל", "ירושה", "ומתנה", "לא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev disqualifies (lastCase followYohanan : Bool) := lastCase && !followYohanan
abbrev returnAtJubilee (purchase : Bool) := purchase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 10 = ["וכן", "אמר", "רב", "אסי", "כולן", "אין", "פוסלין", "חוץ", "מן", "האחרון"] ∧
     (words.drop 11).take 7 = ["יוחנן", "אמר", "אף", "אחרון", "נמי", "אינו", "פוסל"]) ∧
    (disqualifies l false ≠ disqualifies l true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 8 = ["האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"] ∧
     (words.drop 44).take 4 = ["משום", "דבעינן", "לה", "לשמה"] ∧
     (words.drop 56).take 4 = ["אבל", "ירושה", "ומתנה", "לא"]) ∧
    (disqualifies true true = false ∧ returnAtJubilee true ≠ returnAtJubilee false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLastDocumentAndTheBrothersShares
