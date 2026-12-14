import VerifiedTalmud.Catalog
/-! 102a:17–18. Count each of the three named once. He fell ill and undertook not to lecture. -/
namespace Talmud.WhoWalksAtTheHead
open Catalog

def paragraph17 : List String := ["(מלכים", "א", "יג,", "לג)", "אחר", "הדבר", "הזה", "לא", "שב", "ירבעם", "מדרכו", "הרעה", "מאי", "אחר", "אמר", "ר'", "אבא", "אחר", "שתפשו", "הקב\"ה", "לירבעם", "בבגדו", "ואמר", "לו", "חזור", "בך", "ואני", "ואתה", "ובן", "ישי", "נטייל", "בגן", "עדן", "אמר", "לו", "מי", "בראש", "בן", "ישי", "בראש", "אי", "הכי", "לא", "בעינא"]
def paragraph18 : List String := ["ר'", "אבהו", "הוה", "רגיל", "דהוה", "קא", "דריש", "בשלשה", "מלכים", "חלש", "קביל", "עליה", "דלא", "דריש", "כיון"]

def words : List String := paragraph17 ++ paragraph18
abbrev accepts (offered davidLeads : Bool) := offered && !davidLeads
abbrev lectures (ill vowed : Bool) := !(ill && vowed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 16).take 3 = ["אבא", "אחר", "שתפשו"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 7).take 4 = ["לא", "שב", "ירבעם", "מדרכו"]) else
  if p = «rabbi-abahu» then decide ((words.drop 45).take 3 = ["אבהו", "הוה", "רגיל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 7 = ["ואני", "ואתה", "ובן", "ישי", "נטייל", "בגן", "עדן"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i v : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 49).take 9 = ["קא", "דריש", "בשלשה", "מלכים", "חלש", "קביל", "עליה", "דלא", "דריש"]) ∧
    (lectures i v = false ↔ i = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases v <;> decide

end Talmud.WhoWalksAtTheHead
