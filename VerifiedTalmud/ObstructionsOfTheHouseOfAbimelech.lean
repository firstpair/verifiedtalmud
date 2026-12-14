import VerifiedTalmud.Catalog
/-! 92a:11–13. Opinions are numbered 0 for Rabbi Elazar, 1 for the baraita and 2 for Ravina; the flag marks a woman. Rabbi Elazar counts one for men and two for women. He is taken to be the Amora Rabbi Elazar ben Pedat. The baraita counts two and three; Ravina adds the anal sphincter, three for men and four for women. Each opinion adds one for each sex. -/
namespace Talmud.ObstructionsOfTheHouseOfAbimelech
open Catalog

def paragraph11 : List String := ["(בראשית", "כ,", "יח)", "כי", "עצר", "עצר", "ה'", "אמר", "ר'", "אלעזר", "שתי", "עצירות", "הללו", "למה", "אחת", "באיש", "שכבת", "זרע", "שתים", "באשה", "שכבת", "זרע", "ולידה"]
def paragraph12 : List String := ["במתניתא", "תנא", "שתים", "באיש", "שכבת", "זרע", "וקטנים", "שלשה", "באשה", "שכבת", "זרע", "וקטנים", "ולידה"]
def paragraph13 : List String := ["רבינא", "אמר", "שלש", "באיש", "שכבת", "זרע", "וקטנים", "ופי", "טבעת", "ארבעה", "באשה", "שכבת", "זרע", "ולידה", "וקטנים", "ופי", "טבעת:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev closures (opinion : Nat) (woman : Bool) : Nat := opinion + 1 + (if woman then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 3 = ["ר'", "אלעזר", "שתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 36).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 4 = ["אחת", "באיש", "שכבת", "זרע"]) ∧
    (closures 0 false = 1 ∧ closures 0 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 38).take 2 = ["שלש", "באיש"]) ∧
    (closures 2 false = 3 ∧ closures 2 true = 4 ∧ closures 1 true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObstructionsOfTheHouseOfAbimelech
