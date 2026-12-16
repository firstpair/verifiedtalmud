import VerifiedTalmud.Catalog
/-! 81b:3–4. Contrast the obstructing barrier with the permitted nets and traps in this agreement among tribes. Naphtali denotes the tribe. A strip of one full trap-rope length adds exactly that much to the measured extent in this direction. -/
namespace Talmud.FishingRightsAndPassageOnTheLake
open Catalog

def paragraph3 : List String := ["ומחכין", "בימה", "של", "טבריא", "ובלבד", "שלא", "יפרוס", "קלע", "ויעמיד", "את", "הספינה", "אבל", "צד", "הוא", "ברשתות", "ובמכמרות", "ת\"ר", "בראשונה", "התנו", "שבטים", "זה", "עם", "זה", "שלא", "יפרוס", "קליעה", "ויעמיד", "את", "הספינה", "אבל", "צד", "הוא", "ברשתות", "ובמכמרות"]
def paragraph4 : List String := ["תנו", "רבנן", "ימה", "של", "טבריא", "בחלקו", "של", "נפתלי", "היתה", "ולא", "עוד", "אלא", "שנטל", "מלא", "חבל", "חרם", "בדרומה", "לקיים", "מה", "שנאמר", "(דברים", "לג,", "כג)", "ים", "ודרום", "ירשה"]

def words : List String := paragraph3 ++ paragraph4
abbrev access137 (blocksBoats : Bool) := !blocksBoats
abbrev strip137 (rope : Nat) := rope

theorem textualCase  :
    ((words.drop 4).take 7 = ["ובלבד", "שלא", "יפרוס", "קלע", "ויעמיד", "את", "הספינה"] ∧
     (words.drop 11).take 5 = ["אבל", "צד", "הוא", "ברשתות", "ובמכמרות"]) ∧
    (access137 true = false ∧ access137 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (lake rope : Nat) :
    ((words.drop 36).take 7 = ["ימה", "של", "טבריא", "בחלקו", "של", "נפתלי", "היתה"] ∧
     (words.drop 47).take 4 = ["מלא", "חבל", "חרם", "בדרומה"]) ∧
    (0 < rope → lake < lake + strip137 rope ∧ lake + strip137 rope - lake = rope) := by
  refine ⟨by decide, ?_⟩
  unfold strip137; omega

end Talmud.FishingRightsAndPassageOnTheLake
