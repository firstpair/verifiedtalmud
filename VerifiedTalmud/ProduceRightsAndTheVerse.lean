import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26b:19–21. The first flag says acquisition for produce counts like acquisition of the item itself. The suggestion assigns that view to Rabbi Meir and its denial to Rabbi Yehuda and Rabbi Shimon, who appear by abbreviation and are not modeled. He says that in general they too treat acquisition for produce like acquisition of the item. The second flag says another source already teaches the case. -/
namespace Talmud.ProduceRightsAndTheVerse
open Catalog

def paragraph19 : List String := ["לימא", "בהא", "קא", "מיפלגי", "דר\"מ", "סבר", "קנין", "פירות", "כקנין", "הגוף", "דמי"]
def paragraph20 : List String := ["ר'", "יהודה", "ור\"ש", "סברי", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]
def paragraph21 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "בעלמא", "לר\"ש", "ור\"י", "קנין", "פירות", "כקנין", "הגוף", "דמי"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev verseNeeded (produceLikeBody otherSource : Bool) := produceLikeBody && !otherSource

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 22).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph19.drop 4).take 2 = ["דר\"מ", "סבר"]) else
  if p = «shimon-bar-yochai» then decide ((paragraph21.drop 6).take 2 = ["לר\"ש", "ור\"י"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph21.drop 7).take 2 = ["ור\"י", "קנין"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["לימא", "בהא", "קא", "מיפלגי"]) ∧
    (verseNeeded false o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 21).take 6 = ["אמר", "רב", "נחמן", "בר", "יצחק", "בעלמא"]) ∧
    (verseNeeded true o = true ↔ o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ProduceRightsAndTheVerse
