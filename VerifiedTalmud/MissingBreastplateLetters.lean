import VerifiedTalmud.Catalog
/-! 73b:8. Assume an alphabet of twenty-two letters, of which the paragraph says two are absent from the names of the tribes. Each answer supplies one missing letter, the first from the names of the patriarchs and the second from the phrase Rav Aḥa bar Yaakov cites. -/
namespace Talmud.MissingBreastplateLetters
open Catalog

def words : List String := ["והא", "לא", "כתיב", "בהו", "צד\"י", "אמר", "רב", "שמואל", "בר", "יצחק", "אברהם", "יצחק", "ויעקב", "כתיב", "שם", "והא", "לא", "כתיב", "טי\"ת", "אמר", "רב", "אחא", "בר", "יעקב", "שבטי", "ישורון", "כתיב", "שם"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 7).take 3 = ["שמואל", "בר", "יצחק"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 21).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «abraham» then decide ((words.drop 10).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 10).take 2 = ["אברהם", "יצחק"]) else
  if p = «jacob» then decide ((words.drop 12).take 1 = ["ויעקב"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 10).take 5 = ["אברהם", "יצחק", "ויעקב", "כתיב", "שם"]) ∧
    (n = 22 → m = 2 → n - m = 20) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m a b : Nat) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 24).take 4 = ["שבטי", "ישורון", "כתיב", "שם"]) ∧
    (m = 2 → a = 1 → b = 1 → m - a - b = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MissingBreastplateLetters
