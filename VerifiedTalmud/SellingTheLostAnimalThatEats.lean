import VerifiedTalmud.Catalog
/-! 28b:21–22. The first flag marks an animal that works, the second one that eats. One that eats without working is sold, so that its value is not eaten up. The first flag marks permission to use the money, the second that it was lost. Since he may use it, he is liable if it is lost. -/
namespace Talmud.SellingTheLostAnimalThatEats
open Catalog

def paragraph21 : List String := ["ושאינו", "עושה", "ואוכל:", "תנו", "רבנן", "והשבותו", "לו", "ראה", "היאך", "תשיבנו", "לו", "שלא", "יאכיל", "עגל", "לעגלים", "וסיח", "לסייחין", "אווזא", "לאווזין", "ותרנגול", "לתרנגולין:"]
def paragraph22 : List String := ["מה", "יהא", "בדמים", "רבי", "טרפון", "אומר", "ישתמש", "וכו':", "עד", "כאן", "לא", "פליגי"]

def words : List String := paragraph21 ++ paragraph22
abbrev mustSell (works eats : Bool) : Bool := eats && !works
abbrev liableIfLost (mayUse lost : Bool) : Bool := mayUse && lost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 24).take 3 = ["רבי", "טרפון", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 11).take 4 = ["שלא", "יאכיל", "עגל", "לעגלים"]) ∧
    (mustSell false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 24).take 4 = ["רבי", "טרפון", "אומר", "ישתמש"]) ∧
    (liableIfLost true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SellingTheLostAnimalThatEats
