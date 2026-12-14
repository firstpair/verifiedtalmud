import VerifiedTalmud.Catalog
/-! 31a:8–9. Appeal 1 is to beauty, 2 to family and 3 to a choice for the sake of Heaven. The beautiful made the first, those of lineage the second and the rest the third. The record stores the chain of transmission stated in the paragraph. Rabbi Elazar is taken as the amora ben Pedat, whom Ulla Bira’a cites. -/
namespace Talmud.ThreeAppealsInTheVineyards
open Catalog

def paragraph8 : List String := ["מיוחסות", "שבהן", "היו", "אומרות", "בחור", "וכו':", "תנו", "רבנן", "יפיפיות", "שבהן", "מה", "היו", "אומרות", "תנו", "עיניכם", "ליופי", "שאין", "האשה", "אלא", "ליופי", "מיוחסות", "שבהן", "מה", "היו", "אומרות", "תנו", "עיניכם", "למשפחה", "לפי", "שאין", "האשה", "אלא", "לבנים", "מכוערות", "שבהם", "מה", "היו", "אומרות", "קחו", "מקחכם", "לשום", "שמים", "ובלבד", "שתעטרונו", "בזהובים"]
def paragraph9 : List String := ["אמר", "עולא", "ביראה", "אמר", "רבי", "אלעזר", "עתיד", "הקדוש", "ברוך", "הוא", "לעשות", "מחול", "לצדיקים", "והוא", "יושב", "ביניהם", "בגן", "עדן", "וכל", "אחד", "ואחד", "מראה", "באצבעו", "שנאמ'", "(ישעיהו", "כה,", "ט)", "ואמר", "ביום", "ההוא", "הנה", "אלהינו", "זה", "קוינו", "לו", "ויושיענו", "זה", "ה'", "קוינו", "לו", "נגילה", "ונשמחה", "בישועתו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev appeal (beautiful lineage : Bool) : Nat := if beautiful then 1 else if lineage then 2 else 3
abbrev source (p : Person) : Option Person := if p = «ulla-of-the-city-of-biraa» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «ulla-of-the-city-of-biraa» then decide ((words.drop 45).take 3 = ["אמר", "עולא", "ביראה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 48).take 4 = ["אמר", "רבי", "אלעזר", "עתיד"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ulla-of-the-city-of-biraa» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 3 = ["תנו", "עיניכם", "ליופי"] ∧
     (words.drop 25).take 3 = ["תנו", "עיניכם", "למשפחה"] ∧
     (words.drop 38).take 4 = ["קחו", "מקחכם", "לשום", "שמים"]) ∧
    (appeal true l = 1 ∧ appeal false true = 2 ∧ appeal false false = 3) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «ulla-of-the-city-of-biraa» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 51).take 7 = ["עתיד", "הקדוש", "ברוך", "הוא", "לעשות", "מחול", "לצדיקים"]) ∧
    (source «ulla-of-the-city-of-biraa» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeAppealsInTheVineyards
