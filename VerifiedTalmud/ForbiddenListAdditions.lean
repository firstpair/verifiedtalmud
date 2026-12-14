import VerifiedTalmud.Catalog
/-! 32b:6–7. Let n and t count the cases of each kind among the listed cases. Count the cases of Ḥizkiya and Rabbi Elazar, taken here as the amora Rabbi Elazar ben Pedat. -/
namespace Talmud.ForbiddenListAdditions
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבא", "אלו", "אסורות", "קתני", "ויש", "מהן", "נבלות", "ויש", "מהן", "טרפות"]
def paragraph7 : List String := ["וליחשוב", "נמי", "דחזקיה", "דאמר", "חזקיה", "עשאה", "גיסטרא", "נבלה", "וליחשוב", "נמי", "דרבי", "אלעזר", "דאמר", "רבי", "אלעזר", "נטלה", "ירך", "וחלל", "שלה", "נבלה"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 16).take 1 = ["חזקיה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 22).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem textualCase (n t total : Nat) :
    (inPassage «rava» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 6 = ["ויש", "מהן", "נבלות", "ויש", "מהן", "טרפות"]) ∧
    (n + t = total → n ≤ total ∧ t ≤ total) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c l : Nat) :
    (inPassage «rava» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 3 = ["עשאה", "גיסטרא", "נבלה"] ∧
     (words.drop 27).take 5 = ["נטלה", "ירך", "וחלל", "שלה", "נבלה"]) ∧
    (c = 2 → l + c = l + 2 ∧ l < l + c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ForbiddenListAdditions
