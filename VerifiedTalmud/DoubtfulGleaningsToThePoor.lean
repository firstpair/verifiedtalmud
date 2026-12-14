import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 134a:11–12. The flags mark certain gleanings and a doubt. Either suffices. Count gleanings, forgotten sheaves and the corner. Rabbi Yoḥanan, who cites the teaching, is not named in these paragraphs. -/
namespace Talmud.DoubtfulGleaningsToThePoor
open Catalog

def paragraph11 : List String := ["רבי", "מאיר", "אומר", "הכל", "לעניים", "שספק", "לקט", "לקט"]
def paragraph12 : List String := ["אמר", "ליה", "אל", "תקניטני", "שבלשון", "יחיד", "אני", "שונה", "אותה", "דתניא", "ר'", "יהודה", "בן", "אגרא", "אומר", "משום", "רבי", "מאיר", "ספק", "לקט", "לקט", "ספק", "שכחה", "שכחה", "ספק", "פאה", "פאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev toPoor (certainGleaning doubtful : Bool) := certainGleaning || doubtful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 4 = ["רבי", "מאיר", "אומר", "הכל"]) else
  if p = «rabbi-yehudah-b-agra» then decide ((words.drop 19).take 3 = ["יהודה", "בן", "אגרא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-agra» = true ∧
     (words.drop 5).take 3 = ["שספק", "לקט", "לקט"]) ∧
    (toPoor false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l s p : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-agra» = true ∧
     (words.drop 26).take 9 = ["ספק", "לקט", "לקט", "ספק", "שכחה", "שכחה", "ספק", "פאה", "פאה"]) ∧
    (l = 1 → s = 1 → p = 1 → l + s + p = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DoubtfulGleaningsToThePoor
