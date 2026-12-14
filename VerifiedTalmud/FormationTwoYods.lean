import VerifiedTalmud.Catalog
/-! 61a:3. Check the orthographic premise of Rav Naḥman bar Rav Ḥisda’s reading. Remove the first two letters of the cited form. The remaining string matches the noun in each of the two clauses. -/
namespace Talmud.FormationTwoYods
open Catalog

def words : List String := ["דרש", "רב", "נחמן", "בר", "רב", "חסדא", "מאי", "דכתיב", "(בראשית", "ב,", "ז)", "וייצר", "ה'", "אלהים", "את", "האדם", "בשני", "יודי\"ן", "שני", "יצרים", "ברא", "הקב\"ה", "אחד", "יצר", "טוב", "ואחד", "יצר", "רע"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def written := letters (words.getD 11 "")

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-hisda» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-hisda» = true ∧
     (words.drop 11).take 5 = ["וייצר", "ה'", "אלהים", "את", "האדם"] ∧
     (words.drop 16).take 2 = ["בשני", "יודי\"ן"]) ∧
    (written.count 'י' = 2 ∧ (written.drop 1).take 2 = ['י','י']) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-hisda» = true ∧
     (words.drop 22).take 6 = ["אחד", "יצר", "טוב", "ואחד", "יצר", "רע"]) ∧
    (written.drop 2 = letters (words.getD 23 "") ∧ written.drop 2 = letters (words.getD 26 "")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FormationTwoYods
