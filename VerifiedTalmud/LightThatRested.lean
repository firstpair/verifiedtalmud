import VerifiedTalmud.Catalog
/-! 53a:1–2. The flag says whether the light was used for forbidden labor; kindling for the sick was permitted. Light that rested from forbidden labor; light used for a transgression is not blessed. -/
namespace Talmud.LightThatRested
open Catalog

def paragraph1 : List String := ["אי", "נימא", "לא", "שבת", "מחמת", "מלאכה", "אפילו", "ממלאכה", "דהתירא", "והתניא", "אור", "של", "חיה", "ושל", "חולה", "מברכין", "עליו"]
def paragraph2 : List String := ["אר\"נ", "בר", "יצחק", "מאי", "שבת", "ששבת", "מחמת", "מלאכת", "עבירה", "תנ\"ה", "עששית", "שהיתה", "דולקת", "והולכת", "כל", "היום", "כולו", "למ\"ש", "מברכין", "עליה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev bless2392 (forbiddenLabor : Bool) : Bool := !forbiddenLabor

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 17).take 3 = ["אר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 7 = ["אור", "של", "חיה", "ושל", "חולה", "מברכין", "עליו"]) ∧
    (bless2392 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 6 = ["מאי", "שבת", "ששבת", "מחמת", "מלאכת", "עבירה"]) ∧
    (bless2392 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LightThatRested
